-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DirContinuity

private theorem continuous_integral_indicator_Iio_of_singletons
    {μ : Measure ℝ} (hμ : ∀ x : ℝ, μ {x} = 0)
    {g : ℝ → ℝ} (hg : Integrable g μ) :
    Continuous (fun u : ℝ => ∫ x, (Iio u).indicator g x ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto (fun u : ℝ => ∫ x, (Iio u).indicator g x ∂μ)
    (𝓝 t) (𝓝 (∫ x, (Iio t).indicator g x ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖g x‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun u =>
      (hg.indicator measurableSet_Iio).aestronglyMeasurable
  · refine Eventually.of_forall fun u => Eventually.of_forall fun x => ?_
    by_cases hx : x < u
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  · have hne : ∀ᵐ x ∂μ, x ≠ t := by
      simp [ae_iff, hμ]
    filter_upwards [hne] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [Ioi_mem_nhds h] with u hu
      have hxu : x < u := hu
      simp [Set.indicator, h, hxu]
    · filter_upwards [Iio_mem_nhds h] with u hu
      have hux : u < x := hu
      simp [Set.indicator, not_lt_of_ge h.le, not_lt_of_ge hux.le]

private theorem integral_toReal_Ioo (f : ℝ → ℝ≥0∞)
    (hm : ∀ T > 0, AEMeasurable f (volume.restrict (Ioo 0 T)))
    (hf : ∀ T > 0, (∫⁻ t in Ioo 0 T, f t) < ⊤)
    (u : ℝ) :
    (∫ x in Ioo 0 u, (f x).toReal) = (∫⁻ x in Ioo 0 u, f x).toReal := by
  by_cases hu : 0 < u
  · have hfin : ∀ᵐ x ∂volume.restrict (Ioo 0 u), f x < ⊤ := by
      exact ae_lt_top' (hm u hu) (hf u hu).ne
    exact integral_toReal (hm u hu) hfin
  · simp [Ioo_eq_empty_of_le (le_of_not_gt hu)]

theorem primitive_continuous (f : ℝ → ℝ≥0∞)
    (hm : ∀ T > 0, AEMeasurable f (volume.restrict (Ioo 0 T)))
    (hf : ∀ T > 0, (∫⁻ t in Ioo 0 T, f t) < ⊤) :
    ContinuousOn (fun T => (∫⁻ t in Ioo 0 T, f t).toReal) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  let b := t + 1
  have htb : t < b := by
    dsimp [b]
    linarith
  have hb : 0 < b := lt_of_le_of_lt ht0 htb
  let μ := volume.restrict (Ioo 0 b)
  let g : ℝ → ℝ := fun x => (f x).toReal
  have hμ (x : ℝ) : μ {x} = 0 := by
    have hx : volume ({x} : Set ℝ) = 0 := by
      rw [← Set.Icc_self, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
    dsimp only [μ]
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left hx
  have hg : Integrable g μ :=
    integrable_toReal_of_lintegral_ne_top (hm b hb) (hf b hb).ne
  have heq (u : ℝ) (hu : u < b) :
      (∫ x, (Iio u).indicator g x ∂μ) = (∫⁻ x in Ioo 0 u, f x).toReal := by
    have hinter : Iio u ∩ Ioo 0 b = Ioo 0 u := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hu⟩⟩
    dsimp only [μ, g]
    rw [integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hinter]
    exact integral_toReal_Ioo f hm hf u
  have hc : Tendsto (fun u : ℝ => ∫ x, (Iio u).indicator g x ∂μ)
      (𝓝[Ici 0] t) (𝓝 (∫ x, (Iio t).indicator g x ∂μ)) :=
    (continuous_integral_indicator_Iio_of_singletons hμ hg).continuousWithinAt
  rw [heq t htb] at hc
  apply hc.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with u hu
  exact heq u hu

end Finn.DirContinuity
