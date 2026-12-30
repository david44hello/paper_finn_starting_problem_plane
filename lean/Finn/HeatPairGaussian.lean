-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HeatPairSpec

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.HeatPair

open Vorticity FreeLift Adjoint

variable {s t u r : ℝ} {h : Speed} {M R : ℝ → Scalar}

/-! Gaussian estimates for the moving center.  Only the norm of each
spatial slice needs a bound uniform on compact subintervals of time. -/

variable {τ : ℝ}

theorem mass (hτ : 0 < τ) (d : Plane) :
    (∫ x, heatDensity τ (x - d)) = 1 := by
  rw [integral_sub_right_eq_self (heatDensity τ) d, integral_heatDensity hτ]

theorem int_density (hτ : 0 < τ) (d : Plane) :
    Integrable (fun x => heatDensity τ (x - d)) :=
  Integrable.of_integral_ne_zero ((mass hτ d).trans_ne one_ne_zero)

/-- Dominate a quadratic factor by doubling the variance. -/
theorem moment (hτ : 0 < τ) (x : Plane) :
    heatDensity τ x * (1 + (x.1 ^ 2 + x.2 ^ 2)) ≤
      (2 + 16 * τ) * heatDensity (2*τ) x := by
  have hx : radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
  let q := radius x ^ 2
  let a := q / (8 * τ)
  have ha : 0 ≤ a := by unfold a q; positivity
  have he : (1 + q) ≤ (1 + 8 * τ) * Real.exp a := by
    have hn : 0 ≤ 8 * τ := by positivity
    calc
      1 + q = 1 + 8 * τ * a := by unfold a; field_simp
      _ ≤ (1 + 8 * τ) * (a + 1) := by nlinarith
      _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
  rw [← hx]
  change Real.exp (-q / (4 * τ)) / (4 * Real.pi * τ) * (1 + q) ≤
    (2 + 16 * τ) * (Real.exp (-q / (4 * (2 * τ))) / (4 * Real.pi * (2 * τ)))
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ Real.exp (-q / (4 * τ)) / (4 * Real.pi * τ))).trans_eq ?_
  have heq : Real.exp (-q / (4 * τ)) * Real.exp a = Real.exp (-q / (4 * (2 * τ))) := by
    rw [← Real.exp_add]
    congr 1
    unfold a
    ring
  rw [← heq]
  ring

theorem weighted_int {F : ℝ → Scalar} {k τ : ℝ → ℝ} {d : ℝ → Plane}
    (hm : Joint s t F) (hk : IntegrableOn k (Ioo s t))
    (hτ : ∀ r ∈ Ioo s t, 0 < τ r)
    (hb : ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ x, ‖F r x‖ ≤
      k r * heatDensity (τ r) (x - d r)) :
    Integrable (Function.uncurry F) ((volume.restrict (Ioo s t)).prod volume) := by
  have hdom : ∀ᵐ r ∂volume.restrict (Ioo s t),
      Integrable (F r) ∧ (∫ x, ‖F r x‖) ≤ k r := by
    filter_upwards [hb, AEStronglyMeasurable.prodMk_left hm,
      ae_restrict_mem measurableSet_Ioo] with r hr hm' hr'
    have hi := (int_density (hτ r hr') (d r)).const_mul (k r)
    have hf : Integrable (F r) := hi.mono' hm' (ae_of_all _ hr)
    refine ⟨hf, (integral_mono hf.norm hi hr).trans_eq ?_⟩
    rw [integral_const_mul, mass (hτ r hr'), mul_one]
  refine (integrable_prod_iff hm).mpr ⟨hdom.mono (fun _ hr => hr.1), ?_⟩
  refine hk.mono' (AEStronglyMeasurable.integral_prod_right' (AEStronglyMeasurable.norm hm)) ?_
  filter_upwards [hdom] with r hr
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hr.2

end Finn.HeatPair
