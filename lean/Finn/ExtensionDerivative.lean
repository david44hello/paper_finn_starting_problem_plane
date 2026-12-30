-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ExtensionHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

open Adjoint

/-! ## Differentiating the Gaussian at positive lag -/

/-- The time derivative of the two-dimensional heat density. -/
def densityRate (τ : ℝ) (z : Plane) : ℝ :=
  ((radius z ^ 2 / (4 * τ) - 1) / τ) * heatDensity τ z

variable {u : Field} {τ s : ℝ}

theorem hasDerivAt_density (hτ : 0 < τ) (z : Plane) :
    HasDerivAt (fun r => heatDensity r z) (densityRate τ z) τ := by
  have hd := (((hasDerivAt_const τ (-(radius z ^ 2))).div
    ((hasDerivAt_id' τ).const_mul 4) (by positivity)).exp).div
      ((hasDerivAt_id' τ).const_mul (4 * Real.pi)) (by positivity)
  convert hd using 1
  · rfl
  · unfold densityRate heatDensity
    simp only [Pi.div_apply]
    field_simp
    ring

/-- The polynomial factor in the time derivative is absorbed by doubling
the lag in the Gaussian. -/
theorem densityRate_le (hs : 0 < s) (z : Plane) :
    |densityRate s z| ≤ 4 / s * heatDensity (2 * s) z := by
  let r := radius z ^ 2 / (4*s)
  have hr : 0 ≤ r := by unfold r; positivity
  have h : |r - 1| ≤ 2 * Real.exp (r/2) := by
    rw [abs_le]
    constructor <;> linarith [Real.add_one_le_exp (r/2)]
  rw [densityRate, abs_mul, abs_div, abs_of_pos hs,
    abs_of_nonneg (heatDensity_nonneg hs _)]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hs.le)
    (heatDensity_nonneg hs z)).trans_eq ?_
  unfold heatDensity
  rw [show -(radius z ^ 2) / (4 * s) = -r by unfold r; ring,
    show -(radius z ^ 2) / (4 * (2 * s)) = r / 2 + -r by unfold r; ring,
    Real.exp_add]
  ring

private theorem rate_bound (hτ : 0 < τ) (hs : s ∈ Ioo (τ / 2) (2 * τ)) (x z : Plane) (u : Field) :
    ‖densityRate s (x-z) • u z‖ ≤
      (8 / τ * (8 * Real.exp 1)) * ‖heatDensity (4 * (2*τ)) (x-z) • u z‖ := by
  have hp : 0 < s := by linarith [hs.1]
  have h₁ : 4 / s ≤ 8 / τ := (div_le_div_iff₀ hp hτ).mpr (by linarith [hs.1])
  have h₂ := density_bound (s := 2*s) (x := x) (y := x) (show 0 < 2 * τ by positivity)
    (by linarith [hs.1]) (by linarith [hs.2]) (by simp [radius]; positivity) z
  rw [norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (heatDensity_nonneg (by positivity) _), ← mul_assoc, mul_assoc (8 / τ)]
  exact mul_le_mul_of_nonneg_right ((densityRate_le hp _).trans
    (mul_le_mul h₁ h₂ (heatDensity_nonneg (by positivity) _) (by positivity))) (norm_nonneg _)

/-- The time derivative is another absolutely convergent integral. -/
def rate (u : Field) (τ : ℝ) (x : Plane) : Vec :=
  ∫ z, densityRate τ (x-z) • u z

private theorem measurable_rate (hu : MemLp u 2 volume) (s : ℝ) (x : Plane) :
    AEStronglyMeasurable (fun z => densityRate s (x-z) • u z) volume := by
  have hm : Measurable (fun z => densityRate s (x-z)) := by
    unfold densityRate heatDensity radius
    fun_prop
  exact hm.aestronglyMeasurable.smul hu.aestronglyMeasurable

theorem heat_rate (hu : MemLp u 2 volume) (hτ : 0 < τ) (x : Plane) :
    Integrable (fun z => densityRate τ (x-z) • u z) ∧
    HasDerivAt (fun r => heat u r x) (rate u τ x) τ := by
  have hn : Ioo (τ / 2) (2 * τ) ∈ 𝓝 τ := Ioo_mem_nhds (by linarith) (by linarith)
  have hb := (integrable_heat hu (by positivity : 0 < 4 * (2 * τ)) x).norm.const_mul
    (8 / τ * (8 * Real.exp 1))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => heatDensity s (x-z) • u z)
    (F' := fun s z => densityRate s (x-z) • u z) hn ?_ (integrable_heat hu hτ x)
    (measurable_rate hu τ x) ?_ hb ?_
  · filter_upwards [hn] with s hs
    exact (integrable_heat hu (by linarith [hs.1] : 0 < s) x).aestronglyMeasurable
  · exact Eventually.of_forall fun z s hs => rate_bound hτ hs x z u
  · refine Eventually.of_forall fun z s hs => ?_
    exact (hasDerivAt_density (by linarith [hs.1] : 0 < s) (x-z)).smul_const (u z)

theorem continuousAt_rate (hu : MemLp u 2 volume) (hτ : 0 < τ) (x : Plane) :
    ContinuousAt (fun s => rate u s x) τ := by
  have hn : Ioo (τ / 2) (2 * τ) ∈ 𝓝 τ := Ioo_mem_nhds (by linarith) (by linarith)
  have hb := (integrable_heat hu (by positivity : 0 < 4 * (2 * τ)) x).norm.const_mul
    (8 / τ * (8 * Real.exp 1))
  refine continuousAt_of_dominated (F := fun s z => densityRate s (x-z) • u z)
    (Eventually.of_forall fun s => measurable_rate hu s x) ?_ hb ?_
  · filter_upwards [hn] with s hs
    exact Eventually.of_forall fun z => rate_bound hτ hs x z u
  · refine Eventually.of_forall fun z => ?_
    unfold densityRate heatDensity
    fun_prop (disch := positivity)

end Finn.Extension
