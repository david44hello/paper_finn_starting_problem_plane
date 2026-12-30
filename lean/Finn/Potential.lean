-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Reorder
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Finn.KernelSpace

/-- The positive comparison integral in Lemma 8, including the wake weight. -/
def weighted (h : ℝ → ℝ) (K : ℝ → Plane → ℝ) (F : ℝ → Plane → ℝ≥0∞)
    (t : ℝ) (y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((wake y)⁻¹) * (∫⁻ s in Iio t, ∫⁻ z : Plane,
    ‖K (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
      ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0))‖ₑ * F s z)

/-- The causal vector potential with the speed extended by one at negative times. -/
def potential (h : ℝ → ℝ) (L : ℝ → Plane → Tensor →L[ℝ] Vec)
    (f : ℝ → Plane → Tensor) (t : ℝ) (y : Plane) : Vec :=
  ∫ s in Iio t, ∫ z : Plane,
    L (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
      ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0)) (f s z)

/-- Both stages of the Bochner integral defining the potential exist almost everywhere. -/
def ExistsPotential (h : ℝ → ℝ) (L : ℝ → Plane → Tensor →L[ℝ] Vec)
    (f : ℝ → Plane → Tensor) : Prop :=
  ∀ᵐ t : ℝ, ∀ᵐ y : Plane,
    let g := fun (s : ℝ) (z : Plane) =>
      L (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
        ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0)) (f s z)
    (∀ᵐ s ∂volume.restrict (Iio t), Integrable (g s)) ∧
      IntegrableOn (fun s => ∫ z, g s z) (Iio t)

variable {h : ℝ → ℝ} {K : ℝ → Plane → ℝ} {F : ℝ → Plane → ℝ≥0∞}
  {L : ℝ → Plane → Tensor →L[ℝ] Vec} {f : ℝ → Plane → Tensor}

private theorem measurable_shiftedKernel {E : Type} [MeasurableSpace E]
    {A : ℝ → Plane → E} (hh : Start h) (hA : Measurable (Function.uncurry A)) :
    Measurable fun p : ((ℝ × Plane) × ℝ) × Plane =>
      A (p.1.1.1 - p.1.2) (p.1.1.2 - p.2 -
        (ShiftDrift.primitive (ShiftDrift.extendOne h) p.1.1.1 -
          ShiftDrift.primitive (ShiftDrift.extendOne h) p.1.2, 0)) := by
  have hH : Measurable (ShiftDrift.primitive (ShiftDrift.extendOne h)) :=
    (intervalIntegral.continuous_primitive
      (ShiftDrift.intervalIntegrable (ShiftDrift.extendOne_measurable hh.1.measurable)
        (ShiftDrift.extendOne_range hh)) 0).measurable
  exact hA.comp ((measurable_fst.fst.fst.sub measurable_fst.snd).prodMk
    ((measurable_fst.fst.snd.sub measurable_snd).sub
      (((hH.comp measurable_fst.fst.fst).sub (hH.comp measurable_fst.snd)).prodMk
        measurable_const)))

/-- The moving upper endpoint is the measurable condition `s < t` in the joint variables. -/
private theorem measurable_past {E : Type} [MeasurableSpace E] [Zero E]
    {G : (ℝ × Plane) → ℝ → E} (hG : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry fun p s => (Iio p.1).indicator (G p) s) :=
  hG.indicator (measurableSet_lt measurable_snd measurable_fst.fst)

theorem measurable_weighted (hh : Start h) (hK : Measurable (Function.uncurry K))
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (weighted h K F)) := by
  change Measurable (fun p : ℝ × Plane => weighted h K F p.1 p.2)
  simp only [weighted, ← lintegral_indicator measurableSet_Iio]
  apply Measurable.mul
  · unfold wake
    fun_prop
  apply Measurable.lintegral_prod_right
  apply measurable_past
  apply Measurable.lintegral_prod_right
  exact (measurable_shiftedKernel hh hK).eNorm.mul
    (hF.comp (measurable_fst.snd.prodMk measurable_snd))

private theorem measurable_potentialIntegrand (hh : Start h)
    (hL : Measurable (Function.uncurry L)) (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ((ℝ × Plane) × ℝ) × Plane =>
      L (p.1.1.1 - p.1.2) (p.1.1.2 - p.2 -
        (ShiftDrift.primitive (ShiftDrift.extendOne h) p.1.1.1 -
          ShiftDrift.primitive (ShiftDrift.extendOne h) p.1.2, 0)) (f p.1.2 p.2) := by
  have hev : Continuous fun p : (Tensor →L[ℝ] Vec) × Tensor => p.1 p.2 :=
    continuous_fst.clm_apply continuous_snd
  exact hev.measurable.comp ((measurable_shiftedKernel hh hL).prodMk
    (hf.comp (measurable_fst.snd.prodMk measurable_snd)))

theorem measurable_potential (hh : Start h) (hL : Measurable (Function.uncurry L))
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (potential h L f)) := by
  change Measurable (fun p : ℝ × Plane => potential h L f p.1 p.2)
  simp only [potential, ← integral_indicator measurableSet_Iio]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  apply measurable_past
  exact (measurable_potentialIntegrand hh hL hf).stronglyMeasurable.integral_prod_right'.measurable

private theorem eNorm_apply_le (A : Tensor →L[ℝ] Vec) (v : Tensor) :
    ‖A v‖ₑ ≤ ‖‖A‖‖ₑ * ‖v‖ₑ := by
  rw [eNorm_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (A.le_opNorm v)

/-- Pointwise domination holds even before proving finiteness of the positive integral. -/
theorem potential_le_weighted (h : ℝ → ℝ) (L : ℝ → Plane → Tensor →L[ℝ] Vec)
    (f : ℝ → Plane → Tensor) (t : ℝ) (y : Plane) :
    ENNReal.ofReal ((wake y)⁻¹) * ‖potential h L f t y‖ₑ ≤
      weighted h (fun τ y => ‖L τ y‖) (fun s z => ‖f s z‖ₑ) t y := by
  unfold potential weighted
  refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans ?_) _
  refine lintegral_mono fun s => (eNorm_integral_le_lintegral_eNorm _).trans ?_
  exact lintegral_mono fun z => eNorm_apply_le _ _

private theorem ae_finite_of_sq {W : ℝ → Plane → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W)) (hfin : (∫⁻ t, ∫⁻ y, W t y ^ 2) < ⊤) :
    ∀ᵐ t : ℝ, ∀ᵐ y : Plane, W t y < ⊤ := by
  have hm : Measurable (Function.uncurry fun t y => W t y ^ 2) := hW.pow_const (2 : ℕ)
  filter_upwards [ae_lt_top hm.lintegral_prod_right hfin.ne] with t ht
  filter_upwards [ae_lt_top (hm.of_uncurry_left (x := t)) ht.ne] with y hy
  simpa using hy

private theorem weight_ne_zero {y : Plane} (hy : y ≠ 0) :
    ENNReal.ofReal ((wake y)⁻¹) ≠ 0 := by
  apply ne_of_gt
  rw [ENNReal.ofReal_pos, inv_pos, wake]
  by_cases hx : y.1 = 0
  · have hz : y.2 ≠ 0 := fun hz => hy (Prod.ext hx hz)
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr hz)
  · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (abs_pos.mpr hx)) (abs_nonneg _)

/-- The positive comparison controls the absolute integral on the full past cylinder.
The wake weight can be removed except at the single spatial point `0`. -/
theorem existsPotential_of_weighted_lt_top (hh : Start h)
    (hL : Measurable (Function.uncurry L)) (hf : Measurable (Function.uncurry f))
    (hfin : (∫⁻ t, ∫⁻ y,
      weighted h (fun τ y => ‖L τ y‖) (fun s z => ‖f s z‖ₑ) t y ^ 2) < ⊤) :
    ExistsPotential h L f := by
  have hm := measurable_weighted (K := fun τ y => ‖L τ y‖) (F := fun s z => ‖f s z‖ₑ)
    hh hL.norm hf.eNorm
  filter_upwards [ae_finite_of_sq hm hfin] with t ht
  filter_upwards [ht, volume.ae_ne (0 : Plane)] with y hy hy₀
  unfold weighted at hy
  have hbound := ENNReal.lt_top_of_mul_ne_top_right hy.ne (weight_ne_zero hy₀)
  let g := fun p : ℝ × Plane =>
    L (t - p.1) (y - p.2 - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
      ShiftDrift.primitive (ShiftDrift.extendOne h) p.1, 0)) (f p.1 p.2)
  have hg : Measurable g := (measurable_potentialIntegrand hh hL hf).comp
    (((measurable_const (a := (t, y))).prodMk measurable_fst).prodMk measurable_snd)
  have hi : Integrable g ((volume.restrict (Iio t)).prod volume) := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt ((lintegral_prod_le _).trans ?_) hbound
    exact lintegral_mono fun s => lintegral_mono fun z => eNorm_apply_le _ _
  exact ⟨hi.prod_right_ae, hi.integral_prod_left⟩

end Finn.KernelSpace
