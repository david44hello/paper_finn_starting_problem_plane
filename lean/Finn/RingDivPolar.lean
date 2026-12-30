-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RingDiv

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RingDiv

open Vorticity FarSource
variable {f : Scalar} {q : ℝ≥0∞}

theorem rect_set : MeasurableSet rect := measurableSet_Ioo.prod measurableSet_Ioo

theorem annulus_set : MeasurableSet annulus :=
  continuous_radius.measurable measurableSet_Ioo

theorem rect_measure : μ = volume.restrict rect := by
  rw [μ, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rfl

theorem good_point : ∀ᵐ p ∂μ, p ∈ rect := by
  rw [rect_measure]
  exact ae_restrict_mem rect_set

theorem to_target : rect ⊆ polarCoord.target :=
  fun _ hp => ⟨zero_lt_one.trans hp.1.1,hp.2⟩

theorem radius_point {p : Plane} (hp : p ∈ polarCoord.target) :
    radius (polarCoord.symm p) = p.1 :=
  congrArg Prod.fst (polarCoord.right_inv hp)

theorem to_annulus {p : Plane} (hp : p ∈ rect) : polarCoord.symm p ∈ annulus := by
  change radius (polarCoord.symm p) ∈ radii
  rw [radius_point (to_target hp)]
  exact hp.1

theorem cartesian (x : Plane) (hx : x ∈ annulus ∩ polarCoord.source) :
    polarCoord x ∈ rect :=
  ⟨hx.1, (polarCoord.map_source hx.2).2⟩

theorem inverse_iff {p : Plane} (hp : p ∈ polarCoord.target) :
    polarCoord.symm p ∈ annulus ↔ p ∈ rect := by
  change radius (polarCoord.symm p) ∈ radii ↔ p.1 ∈ radii ∧ p.2 ∈ angles
  rw [radius_point hp,and_iff_left (show p.2 ∈ angles from hp.2)]

theorem integrate (g : Scalar) :
    (∫ x, g x ∂dx annulus) = ∫ p, p.1 * g (polarCoord.symm p) ∂μ := by
  have he : ∀ h : Scalar, (∫ p in rect, h p) =
      ∫ p in polarCoord.target, rect.indicator h p := by
    intro h
    rw [integral_indicator rect_set,Measure.restrict_restrict rect_set,
      inter_eq_self_of_subset_left to_target]
  rw [dx, ← integral_indicator annulus_set, ← integral_comp_polarCoord_symm, rect_measure, he]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  by_cases h : p ∈ rect
  · rw [indicator_of_mem h, indicator_of_mem (to_annulus h),smul_eq_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt (inverse_iff hp).mp h),smul_zero]

theorem integrate_pos (g : Plane → ℝ≥0∞) :
    (∫⁻ x, g x ∂dx annulus) = ∫⁻ p, ENNReal.ofReal p.1 * g (polarCoord.symm p) ∂μ := by
  rw [dx, ← lintegral_indicator annulus_set, ← lintegral_comp_polarCoord_symm, rect_measure]
  have he : ∀ h : Plane → ℝ≥0∞, (∫⁻ p in rect, h p) =
      ∫⁻ p in polarCoord.target, rect.indicator h p := by
    intro h
    rw [lintegral_indicator rect_set,Measure.restrict_restrict rect_set,
      inter_eq_self_of_subset_left to_target]
  rw [he]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  by_cases h : p ∈ rect
  · rw [indicator_of_mem h,indicator_of_mem (to_annulus h),smul_eq_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt (inverse_iff hp).mp h),smul_zero]

theorem radial_weights {p : Plane} (hp : p ∈ rect) :
    1 ≤ ENNReal.ofReal p.1 ∧ ENNReal.ofReal p.1 ≤ 2 :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal hp.1.1.le,
    by simpa using ENNReal.ofReal_le_ofReal (hp.1.2.le.trans (by norm_num : (3/2:ℝ) ≤ 2))⟩

theorem polar_measurable : Measurable polarCoord := by
  change Measurable (fun x : Plane => (radius x, Complex.arg (Complex.equivRealProd.symm x)))
  exact continuous_radius.measurable.prodMk (Complex.measurable_arg.comp Complex.equivRealProdCLM.symm.continuous.measurable)

theorem lower : Measure.map polarCoord.symm μ ≤ dx annulus := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply continuous_polarCoord_symm.measurable hs,
    ← MeasureTheory.setLIntegral_one, ← MeasureTheory.setLIntegral_one (μ := dx annulus),
    ← lintegral_indicator hs, integrate_pos,
    ← lintegral_indicator (continuous_polarCoord_symm.measurable hs)]
  refine lintegral_mono_ae ?_
  filter_upwards [good_point] with p hp
  by_cases h : polarCoord.symm p ∈ s
  · rw [indicator_of_mem (show p ∈ polarCoord.symm ⁻¹' s from h),indicator_of_mem h,mul_one]
    exact (radial_weights hp).1
  · rw [indicator_of_notMem (show p ∉ polarCoord.symm ⁻¹' s from h),indicator_of_notMem h,mul_zero]

theorem outwards : QuasiMeasurePreserving polarCoord.symm μ (dx annulus) :=
  ⟨continuous_polarCoord_symm.measurable.aemeasurable, Measure.absolutelyContinuous_of_le lower⟩

theorem upper : Measure.map polarCoord (dx annulus) ≤ (2 : ℝ≥0∞) • μ := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply polar_measurable hs,smul_apply,smul_eq_mul,
    ← setLIntegral_one (μ := dx annulus), ← lintegral_indicator (polar_measurable hs),
    integrate_pos, ← setLIntegral_one (μ := μ), ← lintegral_indicator hs,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [good_point] with p hp
  have he := polarCoord.right_inv (to_target hp)
  by_cases h : p ∈ s
  · rw [indicator_of_mem h, indicator_of_mem (show polarCoord.symm p ∈ polarCoord ⁻¹' s
      from show polarCoord (polarCoord.symm p) ∈ s by rwa [he]),mul_one,mul_one]
    exact (radial_weights hp).2
  · rw [indicator_of_notMem h, indicator_of_notMem (show polarCoord.symm p ∉ polarCoord ⁻¹' s
      from show polarCoord (polarCoord.symm p) ∉ s by rwa [he]),mul_zero,mul_zero]

theorem inwards : QuasiMeasurePreserving polarCoord (dx annulus) μ :=
  ⟨polar_measurable.aemeasurable, Measure.absolutelyContinuous_of_le_smul upper⟩

end Finn.RingDiv
