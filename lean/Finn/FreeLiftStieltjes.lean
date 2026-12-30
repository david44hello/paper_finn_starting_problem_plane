-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Tested

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.FreeLift

open Finn.Weak Finn.Tested

/-! Integration by parts with the continuous Stieltjes speed. We integrate
over a triangle for the product of dh and Lebesgue measure. This also
allows a singular continuous component of the acceleration. -/

variable {s t : ℝ} {h : StieltjesFunction ℝ} {φ ψ : ℝ → ℝ}

theorem measure_open (hh : Continuous h) (hst : s ≤ t) :
    h.measure.real (Ioo s t) = h t - h s := by
  rw [Measure.real, StieltjesFunction.measure_Ioo,
    (hh.continuousAt (x := t)).continuousWithinAt.leftLim_eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (h.mono hst))]

private theorem primitive (hc : ContinuousOn φ (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt φ (ψ r) r) (hi : IntegrableOn ψ (Ioo s t))
    {u : ℝ} (hu : u ∈ Icc s t) :
    (∫ r in Ioo u t, ψ r) = φ t - φ u := by
  have hsub : Ioo u t ⊆ Ioo s t := Ioo_subset_Ioo hu.1 le_rfl
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2
    (hc.mono (Icc_subset_Icc hu.1 le_rfl)) (fun r hr => hd r (hsub hr))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2).mpr (hi.mono_set hsub))

private theorem triangle (hh : Continuous h) (hi : IntegrableOn ψ (Ioo s t)) :
    (∫ u in Ioo s t, ∫ r in Ioo u t, ψ r ∂volume ∂h.measure) =
      ∫ r in Ioo s t, (h r - h s) * ψ r := by
  let μ := h.measure.restrict (Ioo s t)
  let ν := volume.restrict (Ioo s t)
  have : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_restrict, StieltjesFunction.measure_Ioo]
    exact ENNReal.ofReal_ne_top
  let F := fun u r : ℝ => if u < r then ψ r else 0
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    exact (Integrable.comp_snd hi μ).indicator (measurableSet_lt measurable_fst measurable_snd)
  calc
    _ = ∫ u, ∫ r, F u r ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      change _ = ∫ r, (Ioi u).indicator ψ r ∂ν
      rw [integral_indicator measurableSet_Ioi]
      have he : Ioi u ∩ Ioo s t = Ioo u t := by
        ext r
        exact ⟨fun h' => ⟨h'.1, h'.2.2⟩, fun h' => ⟨h'.1, hu.1.trans h'.1, h'.2⟩⟩
      rw [show ν = volume.restrict (Ioo s t) from rfl,
        Measure.restrict_restrict measurableSet_Ioi, he]
    _ = ∫ r, ∫ u, F u r ∂μ ∂ν := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      change (∫ u, (Iio r).indicator (fun _ => ψ r) u ∂μ) = _
      rw [integral_indicator measurableSet_Iio, show μ = h.measure.restrict (Ioo s t) from rfl,
        Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioo_inter_Iio,
        min_eq_right hr.2.le, setIntegral_const, measure_open hh hr.1.le, smul_eq_mul]

/-- The derivative is required only in the open interval. -/
theorem stieltjes_product (hh : Continuous h) (hst : s ≤ t) (hc : ContinuousOn φ (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt φ (ψ r) r) (hi : IntegrableOn ψ (Ioo s t)) :
    h t * φ t = h s * φ s + (∫ r in Ioo s t, h r * ψ r) +
      ∫ r in Ioo s t, φ r ∂h.measure := by
  have : IsFiniteMeasure (h.measure.restrict (Ioo s t)) := by
    rw [isFiniteMeasure_restrict, StieltjesFunction.measure_Ioo]
    exact ENNReal.ofReal_ne_top
  have hφ : IntegrableOn φ (Ioo s t) h.measure :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hψ : IntegrableOn (fun r => h r * ψ r) (Ioo s t) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.continuousOn
      (s := Icc s t))
    exact Integrable.bdd_mul hi hh.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => hC r (Ioo_subset_Icc_self hr))
  have he : (∫ u in Ioo s t, φ t - φ u ∂h.measure) =
      ∫ r in Ioo s t, h r * ψ r - h s * ψ r := by
    simp_rw [← sub_mul]
    refine Eq.trans ?_ (triangle hh hi)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (primitive hc hd hi (Ioo_subset_Icc_self hu)).symm
  rw [integral_sub (integrable_const _) hφ, setIntegral_const, measure_open hh hst,
    smul_eq_mul, integral_sub hψ (Integrable.const_mul hi _), integral_const_mul,
    primitive hc hd hi (left_mem_Icc.mpr hst)] at he
  linear_combination he

end Finn.FreeLift
