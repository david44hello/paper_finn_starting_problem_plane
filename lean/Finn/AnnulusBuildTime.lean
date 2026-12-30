-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.AnnulusBuild

/-! Differentiate a tested orbit after subtracting its initial trace.
The extension by zero is Lipschitz across the diagonal. Its derivative
on the diagonal is immaterial for any atomless source measure. -/

variable {s b t u C : ℝ} {μ : Measure ℝ} {f d : ℝ → ℝ → ℝ}

private def cut (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ → ℝ := (Iio x).indicator (f x)

private theorem cut_lip (hu : u ∈ Ioo s b) (hC : 0 ≤ C)
    (h₀ : Tendsto (fun x => f x u) (𝓝[>] u) (𝓝 0))
    (hd : ∀ x ∈ Ioo u b, HasDerivAt (fun r => f r u) (d x u) x)
    (hb : ∀ x ∈ Ioo u b, ‖d x u‖ ≤ C) :
    LipschitzOnWith (Real.nnabs C) (fun x => cut f x u) (Ioo s b) := by
  have H (x y : ℝ) (hx : x ∈ Ioo u b) (hy : y ∈ Ioo u b) :
      ‖f x u - f y u‖ ≤ C * ‖x-y‖ :=
    (convex_Ioo u b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt) hb hy hx
  have side (x y : ℝ) (hx : x ∈ Ioo u b) (hy : ¬ u < y) :
      ‖f x u‖ ≤ C * ‖x-y‖ := by
    have h : ‖f x u - 0‖ ≤ C * ‖x-u‖ := by
      have hi : Tendsto (fun z : ℝ => z) (𝓝[>] u) (𝓝 u) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub h₀).norm
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hi).norm) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds hu.2)] with z hz hz'
      exact H x z hx ⟨hz,hz'⟩
    rw [sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.1.le),
      Real.norm_of_nonneg (sub_nonneg.mpr ((le_of_not_gt hy).trans hx.1.le))]
    exact sub_le_sub_left (le_of_not_gt hy) _
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm, show (Real.nnabs C : ℝ) = C from abs_of_nonneg hC]
  by_cases h : u < x <;> by_cases k : u < y
  · simpa [cut,h,k] using H x y ⟨h,hx.2⟩ ⟨k,hy.2⟩
  · simpa [cut,h,k] using side x y ⟨h,hx.2⟩ k
  · simpa [cut,h,k,norm_sub_rev y x] using side y x ⟨k,hy.2⟩ h
  · simp [cut,h,k,mul_nonneg hC]

private theorem cut_int (ht : t ∈ Ioo s b) (hi : IntegrableOn (f t) (Ioo s t) μ) :
    IntegrableOn (cut f t) (Ioo s b) μ ∧
    (∫ u in Ioo s b, cut f t u ∂μ) = ∫ u in Ioo s t, f t u ∂μ := by
  have he : Iio t ∩ Ioo s b = Ioo s t := by
    rw [inter_comm, Ioo_inter_Iio, min_eq_right ht.2.le]
  unfold cut IntegrableOn
  rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, he]
  exact ⟨hi,rfl⟩

theorem deriv_integral [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    (ht : t ∈ Ioo s b) (hC : 0 ≤ C)
    (hi : ∀ x ∈ Ioo s b, IntegrableOn (f x) (Ioo s x) μ)
    (hj : IntegrableOn (d t) (Ioo s t) μ)
    (h₀ : ∀ u ∈ Ioo s b, Tendsto (fun x => f x u) (𝓝[>] u) (𝓝 0))
    (hd : ∀ u ∈ Ioo s b, ∀ x ∈ Ioo u b, HasDerivAt (fun r => f r u) (d x u) x)
    (hb : ∀ u ∈ Ioo s b, ∀ x ∈ Ioo u b, ‖d x u‖ ≤ C) :
    HasDerivAt (fun x => ∫ u in Ioo s x, f x u ∂μ) (∫ u in Ioo s t, d t u ∂μ) t := by
  have H (x : ℝ) (hx : x ∈ Ioo s b) := cut_int hx (hi x hx)
  have J := cut_int ht hj
  have hn : ∀ᶠ x in 𝓝 t, x ∈ Ioo s b := isOpen_Ioo.mem_nhds ht
  have : IsFiniteMeasure (μ.restrict (Ioo s b)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono Ioo_subset_Icc_self).trans_lt
      isCompact_Icc.measure_lt_top).ne
  rw [← J.2]
  refine HasDerivAt.congr_of_eventuallyEq (f := fun x => ∫ u in Ioo s b, cut f x u ∂μ)
    ?_ (hn.mono fun x hx => (H x hx).2.symm)
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => C) hn
    (hn.mono fun x hx => (H x hx).1.aestronglyMeasurable) (H t ht).1
    J.1.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact cut_lip hu hC (h₀ u hu) (hd u hu) (hb u hu)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (countable_singleton t).ae_notMem (μ.restrict (Ioo s b))] with u hu hne
    rcases lt_or_gt_of_ne (show u ≠ t from hne) with h | h
    · rw [cut,indicator_of_mem (mem_Iio.mpr h)]
      refine (hd u hu t ⟨h,ht.2⟩).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with x hx
      exact indicator_of_mem (mem_Iio.mpr hx) _
    · rw [cut,indicator_of_notMem (not_lt.mpr h.le : u ∉ Iio t)]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with x hx
      exact indicator_of_notMem (not_lt.mpr hx.le : u ∉ Iio x) _

end Finn.AnnulusBuild
