-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Capacity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace Finn.SmallMass

open Finn.Capacity

/-! ## Logarithmic cutoff in Lemma 3

In polar coordinates the disk contributes the density `r`. On the annulus the
cross term contributes a constant and the squared derivative contributes a
multiple of `1 / r`. We integrate both terms on the closed annulus with positive
inner radius.
-/

private def extra (a r : ℝ) : ℝ :=
  2 * (Real.log (1 / a))⁻¹ + (Real.log (1 / a))⁻¹ ^ 2 * r⁻¹

private def density (a r : ℝ) : ℝ≥0∞ :=
  (Ioc 0 (√a)).indicator ENNReal.ofReal r +
    (Icc a (√a)).indicator (fun x => ENNReal.ofReal (extra a x)) r

private theorem measurable_density (a : ℝ) : Measurable (density a) := by
  unfold density extra
  exact (ENNReal.measurable_ofReal.indicator measurableSet_Ioc).add
    (Measurable.indicator (by fun_prop) measurableSet_Icc)

private theorem density_eq {a : ℝ} (hL : 0 < Real.log (1 / a)) (y : Plane)
    (hr : 0 < radius y) :
    ENNReal.ofReal (radius y) * (ENNReal.ofReal (profile a y)) ^ 2 =
      density a (radius y) := by
  by_cases h : a ≤ radius y ∧ radius y ≤ √a
  · rw [profile, ite_eq_left h.2, ite_eq_left h, density, indicator_of_mem
        (show radius y ∈ Ioc 0 (√a) from ⟨hr, h.2⟩),
        indicator_of_mem (show radius y ∈ Icc a (√a) from h)]
    unfold extra
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_add hr.le (by positivity)]
    congr 1
    field_simp
    ring
  · rw [profile, ite_eq_right h, add_zero, density, indicator_of_notMem
        (show radius y ∉ Icc a (√a) from h), add_zero]
    by_cases hb : radius y ≤ √a <;> simp [indicator, hr, hb]

private theorem mass_polar {a : ℝ} (hL : 0 < Real.log (1 / a)) :
    mass a = (∫⁻ r in Ioi (0 : ℝ), density a r) * ENNReal.ofReal (2 * π) := by
  rw [mass, ← lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ p in polarCoord.target, density a p.1 := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
      have heq : radius (polarCoord.symm p) = p.1 := congrArg Prod.fst (polarCoord.right_inv hp)
      rw [smul_eq_mul, ← heq]
      exact density_eq hL _ (heq.symm ▸ (show 0 < p.1 from hp.1))
    _ = _ := by
      rw [polarCoord_target, Measure.volume_eq_prod,
        setLIntegral_prod_symm (fun p : Plane => density a p.1)
          ((measurable_density a).comp measurable_fst).aemeasurable]
      simp only [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, two_mul]

private theorem disk_lintegral {a : ℝ} (ha : 0 < a) :
    (∫⁻ r in Ioc 0 (√a), ENNReal.ofReal r) = ENNReal.ofReal (a / 2) := by
  have hi : IntegrableOn (fun r : ℝ => r) (Ioc 0 (√a)) := continuous_id.integrableOn_Ioc
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 (√a))] (fun r : ℝ => r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hr.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg a), integral_id, Real.sq_sqrt ha.le]
  norm_num

private theorem annulus_lintegral {a : ℝ} (ha : 0 < a) (hab : a ≤ √a)
    (hL : 0 < Real.log (1 / a)) :
    (∫⁻ r in Icc a (√a), ENNReal.ofReal (extra a r)) =
      ENNReal.ofReal ((2 * (√a - a) + 1 / 2) * (Real.log (1 / a))⁻¹) := by
  have hcont : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a (√a)) :=
    continuousOn_id.inv₀ fun r hr => (ha.trans_le hr.1).ne'
  have hc : IntegrableOn (fun _ : ℝ => 2 * (Real.log (1 / a))⁻¹) (Icc a (√a)) :=
    continuous_const.integrableOn_Icc
  have hm := (hcont.integrableOn_Icc (μ := volume)).integrable.const_mul
    ((Real.log (1 / a))⁻¹ ^ 2)
  have hint : IntegrableOn (extra a) (Icc a (√a)) := hc.integrable.add hm
  have hn : 0 ≤ᵐ[volume.restrict (Icc a (√a))] extra a := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hr' := ha.trans_le hr.1
    change 0 ≤ extra a r
    unfold extra
    positivity
  have hlog : Real.log (√a / a) = Real.log (1 / a) / 2 := by
    rw [Real.log_div (Real.sqrt_pos.2 ha).ne' ha.ne', Real.log_sqrt ha.le,
      one_div, Real.log_inv]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn]
  unfold extra
  rw [integral_add hc hm, integral_const_mul _ (fun r : ℝ => r⁻¹), integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul,
    integral_inv_of_pos ha (Real.sqrt_pos.2 ha), hlog]
  congr 1
  field_simp

/-- Exact squared mass of the cutoff profile, including the cross term. -/
theorem mass_eq {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    mass a = ENNReal.ofReal
      ((a / 2 + (2 * (√a - a) + 1 / 2) * (Real.log (1 / a))⁻¹) * (2 * π)) := by
  have hab := Real.le_sqrt_self_iff.mpr ha1.le
  have hL : 0 < Real.log (1 / a) := Real.log_pos ((one_lt_div ha).2 ha1)
  have hd : Ioc 0 (√a) ⊆ Ioi 0 := fun _ hr => hr.1
  have he : Icc a (√a) ⊆ Ioi 0 := fun _ hr => ha.trans_le hr.1
  have hba := sub_nonneg.mpr hab
  rw [mass_polar hL]
  unfold density
  rw [lintegral_add_left (ENNReal.measurable_ofReal.indicator measurableSet_Ioc),
    setLIntegral_indicator measurableSet_Ioc, setLIntegral_indicator measurableSet_Icc,
    inter_eq_left.mpr hd, inter_eq_left.mpr he, disk_lintegral ha,
    annulus_lintegral ha hab hL, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]

/-- The logarithmic cutoff has vanishing squared mass as the obstacle shrinks. -/
theorem smallMass : Finn.Capacity.SmallMass := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun a : ℝ => (Real.log (1 / a))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
  have hcoeff := ((ha.sqrt.sub ha).const_mul 2).add_const (1 / 2)
  have h := ENNReal.tendsto_ofReal
    (((ha.div_const 2).add (hcoeff.mul hL)).mul_const (2 * π))
  simp only [zero_div, mul_zero, add_zero, zero_mul, ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ha.eventually (gt_mem_nhds zero_lt_one)] with a ha0 ha1
  exact (mass_eq ha0 ha1).symm

end Finn.SmallMass
