-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Finn.Adjoint

/-! The translated heat flow in Lemma 3 is an average of translations by a
probability measure. The translation may depend on the drift in any manner. -/

variable {g : Field} {τ : ℝ} {p : ℝ≥0∞}

def heatDensity (τ : ℝ) (x : Plane) : ℝ :=
  Real.exp (-(radius x ^ 2) / (4*τ)) / (4 * Real.pi * τ)

theorem continuous_heatDensity (τ : ℝ) : Continuous (heatDensity τ) := by
  unfold heatDensity radius
  fun_prop

theorem heatDensity_nonneg (hτ : 0 < τ) (x : Plane) : 0 ≤ heatDensity τ x := by
  unfold heatDensity
  positivity

/-- The product coordinates in `Plane` give the two one-dimensional Gaussian
integrals with the normalization used by `freeAdjoint`. -/
theorem integral_heatDensity (hτ : 0 < τ) : (∫ x, heatDensity τ x) = 1 := by
  let b := (4 * τ)⁻¹
  let F := fun r : ℝ => Real.exp (-b * r ^ 2)
  have hsplit : heatDensity τ =
      fun x : Plane => (F x.1 * F x.2) / (4 * Real.pi * τ) := by
    funext x
    unfold heatDensity radius F b
    rw [Real.sq_sqrt (by positivity), ← Real.exp_add]
    congr 2
    ring
  rw [hsplit, integral_div, Measure.volume_eq_prod, integral_prod_mul F F]
  have heval : (∫ r, F r) = Real.sqrt (Real.pi / b) := integral_gaussian b
  rw [heval, ← sq, Real.sq_sqrt (by unfold b; positivity)]
  unfold b
  rw [div_inv_eq_mul, div_eq_iff (by positivity)]
  ring

def heatMeasure (τ : ℝ) : Measure Plane :=
  volume.withDensity (fun x => ENNReal.ofReal (heatDensity τ x))

theorem probability_heatMeasure (hτ : 0 < τ) : IsProbabilityMeasure (heatMeasure τ) := by
  have hi : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity hτ]; exact one_ne_zero)
  constructor
  rw [heatMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (heatDensity_nonneg hτ)),
    integral_heatDensity hτ, ENNReal.ofReal_one]

theorem integral_heatMeasure (hτ : 0 < τ) (f : Field) :
    (∫ z, f z ∂heatMeasure τ) = ∫ z, heatDensity τ z • f z := by
  rw [heatMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_heatDensity τ).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (heatDensity_nonneg hτ _)]

/-- The defining Bochner integral exists for each translated point. -/
theorem integrable_heat_smul (hg : Continuous g) (hs : HasCompactSupport g)
    (τ : ℝ) (x : Plane) : Integrable (fun z => heatDensity τ (x - z) • g z) := by
  have hc : Continuous (fun z => heatDensity τ (x - z)) :=
    (continuous_heatDensity τ).comp (continuous_const.sub continuous_id)
  exact (hc.smul hg).integrable_of_hasCompactSupport hs.smul_left

theorem freeAdjoint_eq_average (hτ : 0 < τ) (h : Speed) (t : ℝ) (g : Field) (y : Plane) :
    freeAdjoint h t τ g y =
      ∫ z, g (((∫ s in t-τ..t, h s), 0) - z + y) ∂heatMeasure τ := by
  let x : Plane := y + ((∫ s in t-τ..t, h s), 0)
  rw [freeAdjoint, ite_eq_right hτ.ne']
  conv_rhs => simp only [add_comm _ y, ← add_sub_assoc]
  change (∫ z, heatDensity τ (x - z) • g z) = ∫ z, g (x - z) ∂heatMeasure τ
  rw [integral_heatMeasure hτ,
    ← integral_sub_left_eq_self (fun z => heatDensity τ (x - z) • g z) volume x]
  simp only [sub_sub_cancel]

/-- Averaging on a probability space controls the p-th power by the average
of the p-th powers. -/
private theorem eNorm_integral_rpow_le (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hp : 1 ≤ p) (hfin : p ≠ ⊤) (f : Field) (hf : Continuous f) :
    ‖∫ z, f z ∂μ‖ₑ ^ p.toReal ≤ ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h : ‖∫ z, f z ∂μ‖ₑ ≤ eLpNorm f p μ :=
    (eNorm_integral_le_lintegral_eNorm f).trans
      (lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp))
  rw [eLpNorm_eq_eLpNorm' hp0 hfin hf.aestronglyMeasurable] at h
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hfin)]
  exact ENNReal.rpow_le_rpow h ENNReal.toReal_nonneg

/-- The spatial Lᵖ norm of an average is bounded by the p-th mean of the
spatial norms. The estimate will also apply to differences of translates. -/
theorem eLpNorm_average_le (μ : Measure Plane) [IsProbabilityMeasure μ]
    {F : Plane → Field} (hc : Continuous (Function.uncurry F))
    (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    eLpNorm (fun y => ∫ z, F y z ∂μ) p volume ≤
      (∫⁻ z, eLpNorm (fun y => F y z) p volume ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hm : StronglyMeasurable (fun y => ∫ z, F y z ∂μ) :=
    hc.stronglyMeasurable.integral_prod_right
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hfin hm.aestronglyMeasurable]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  calc
    _ ≤ ∫⁻ y, ∫⁻ z, ‖F y z‖ₑ ^ p.toReal ∂μ :=
      lintegral_mono fun y => eNorm_integral_rpow_le μ hp hfin _
        (hc.comp (continuous_const.prodMk continuous_id))
    _ = ∫⁻ z, ∫⁻ y, ‖F y z‖ₑ ^ p.toReal ∂volume ∂μ := by
      apply lintegral_lintegral_swap
      exact (ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp hc)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      have hz : Continuous (fun y => F y z) := hc.comp (continuous_id.prodMk continuous_const)
      rw [eLpNorm_eq_eLpNorm' hp0 hfin hz.aestronglyMeasurable,
        lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hfin)]

/-- Averaging translations against any probability measure contracts finite
Lᵖ norms for p ≥ 1. Tonelli applies to the nonnegative p-th powers. -/
theorem average_shift_le (μ : Measure Plane) [IsProbabilityMeasure μ]
    {d : Plane → Plane} (hd : Continuous d)
    (hg : Continuous g) (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    eLpNorm (fun y => ∫ z, g (d z + y) ∂μ) p volume ≤ eLpNorm g p volume := by
  have hc : Continuous (fun x : Plane × Plane => g (d x.2 + x.1)) :=
    hg.comp ((hd.comp continuous_snd).add continuous_fst)
  refine (eLpNorm_average_le μ (F := fun y z => g (d z + y)) hc hp hfin).trans_eq ?_
  have htrans (z : Plane) :
      eLpNorm (fun y => g (d z + y)) p volume = eLpNorm g p volume :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
      (measurePreserving_add_left volume (d z))
  have hp' := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hfin
  simp [htrans, ← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hp'.ne']

/-- The positive-lag translated Gaussian and the given zero-lag value obey
the same contraction estimate, uniformly in the translation. -/
theorem freeAdjoint_le (hg : Continuous g) (h : Speed) (t : ℝ)
    (hτ : 0 ≤ τ) (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    eLpNorm (freeAdjoint h t τ g) p volume ≤ eLpNorm g p volume := by
  rcases hτ.eq_or_lt with heq | hpos
  · subst τ
    simp [show freeAdjoint h t 0 g = g by ext; simp [freeAdjoint]]
  · let _ := probability_heatMeasure hpos
    rw [funext (freeAdjoint_eq_average hpos h t g)]
    exact average_shift_le (heatMeasure τ) (continuous_const.sub continuous_id) hg hp hfin

/-- In particular all samples define actual L² and L^(6/5) representatives. -/
theorem memLp_freeAdjoint (hg : Continuous g) (hs : HasCompactSupport g)
    (h : Speed) (t : ℝ) (hτ : 0 ≤ τ) (hp : 1 ≤ p) (hfin : p ≠ ⊤) :
    MemLp (freeAdjoint h t τ g) p volume := by
  have hmem : MemLp g p volume := hg.memLp_of_hasCompactSupport hs
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne']
  exact (freeAdjoint_le hg h t hτ hp hfin).trans_lt hmem.eLpNorm_lt_top

end Finn.Adjoint
