-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityMean

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution
namespace Finn.PlaneUnique
open Vorticity

/-! A continuous solution of the scalar distributional ODE is classical
on the open interval. We use a compact time mollifier only on subintervals
whose closures are contained in the time domain. -/

variable {s t a b x : ℝ} {f g : ℝ → ℝ}

private theorem bump_derivative (hf : Continuous f)
    (hw : ∀ η, TimeTest (Ioo s t) η → (∫ r, deriv η r * f r) = 0)
    (φ : ContDiffBump (0 : ℝ)) (hl : s + φ.rOut < x) (hr : x + φ.rOut < t) :
    HasDerivAt (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) 0 x := by
  let ψ := φ.normed (volume : Measure ℝ)
  have hψ : ContDiff ℝ ∞ ψ := φ.contDiff_normed
  have hk : HasCompactSupport ψ := φ.hasCompactSupport_normed
  have hη : TimeTest (Ioo s t) (fun r => ψ (x - r)) := by
    refine ⟨hψ.comp (contDiff_const.sub contDiff_id),
      hk.comp_homeomorph (Homeomorph.subLeft x), ?_⟩
    have hsub : tsupport (fun r => ψ (x - r)) ⊆
        (fun r => x - r) ⁻¹' tsupport ψ := by
      apply closure_minimal _ ((isClosed_tsupport ψ).preimage (by fun_prop))
      exact fun _ h => subset_tsupport ψ h
    intro r h
    have hh : x - r ∈ tsupport ψ := hsub h
    rw [show tsupport ψ = _ from φ.tsupport_normed_eq, Metric.mem_closedBall,
      Real.dist_eq, sub_zero, abs_le] at hh
    exact ⟨by linarith, by linarith⟩
  have hd : deriv (fun r => ψ (x - r)) = fun r => -deriv ψ (x - r) := by
    funext r
    have h := ((hψ.differentiable (by simp) (x-r)).hasDerivAt.comp r
      ((hasDerivAt_id' r).const_sub x)).deriv
    simpa [Function.comp_def] using h
  have he := hw _ hη
  rw [hd] at he
  simp only [neg_mul, integral_neg, neg_eq_zero] at he
  have h := hk.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hψ.of_le (by simp)) (hf.locallyIntegrable (μ := volume)) x
  rw [convolution_lsmul_swap, show (∫ r, deriv ψ (x-r) • f r) = 0 from he] at h
  exact h

private theorem const_on_segment (hf : Continuous f)
    (hw : ∀ η, TimeTest (Ioo s t) η → (∫ r, deriv η r * f r) = 0)
    (ha : s < a) (hab : a < b) (hb : b < t) : f a = f b := by
  obtain ⟨d, _, hd, hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let φ : ℕ → ContDiffBump (0 : ℝ) :=
    fun n => ⟨d n / 2, d n, half_pos (hd n), half_lt_self (hd n)⟩
  let F (n : ℕ) := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hlim (y : ℝ) : Tendsto (fun n => F n y) atTop (𝓝 (f y)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (φ := φ) hd0 hf y
  apply tendsto_nhds_unique_of_eventuallyEq (hlim a) (hlim b)
  filter_upwards [hd0.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    hd0.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hn hn'
  have h (r : ℝ) (hr : r ∈ Icc a b) : HasDerivAt (F n) 0 r :=
    bump_derivative hf hw (φ n) (show s + d n < r by linarith [hr.1])
      (show r + d n < t by linarith [hr.2])
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope (F n) (fun _ => 0) hab
    (fun r hr => (h r hr).continuousAt.continuousWithinAt)
    (fun r hr => h r (Ioo_subset_Icc_self hr))
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
    (sub_pos.mpr hab).ne')).symm

private theorem zero_deriv_const (hst : s < t) (hf : ContinuousOn f (Icc s t))
    (hw : ∀ η, TimeTest (Ioo s t) η → (∫ r, deriv η r * f r) = 0)
    (ha : a ∈ Icc s t) (hb : b ∈ Icc s t) : f a = f b := by
  let F := IccExtend hst.le ((Icc s t).domRestrict f)
  have he (r : ℝ) (hr : r ∈ Icc s t) : F r = f r :=
    IccExtend_of_mem hst.le ((Icc s t).domRestrict f) hr
  have hc : Continuous F :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hf)
  have hz (η) (hη : TimeTest (Ioo s t) η) : (∫ r, deriv η r * F r) = 0 := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun r => ?_)) (hw η hη)
    by_cases hr : r ∈ Ioo s t
    · simp only [he r (Ioo_subset_Icc_self hr)]
    · simp [hη.dt_zero hr]
  obtain ⟨y,hy,hy'⟩ := exists_between hst
  have h : EqOn F (fun _ => F y) (Ioo s t) := by
    intro z hz'
    rcases lt_trichotomy z y with h | rfl | h
    · exact const_on_segment hc hz hz'.1 h hy'
    · rfl
    · exact (const_on_segment hc hz hy h hz'.2).symm
  have heq := h.closure hc continuous_const
  rw [closure_Ioo hst.ne] at heq
  rw [← he a ha, ← he b hb, heq ha, heq hb]

private theorem test_interval (hst : s ≤ t) {η : ℝ → ℝ} (hη : TimeTest (Ioo s t) η)
    (F G : ℝ → ℝ) :
    (∫ r in s..t, deriv η r * F r + η r * G r) =
      ∫ r, deriv η r * F r + η r * G r := by
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  have hn : r ∉ tsupport η := fun h => hr (hη.2.2 h)
  simp [image_eq_zero_of_notMem_tsupport hn, hη.dt_zero hr]

/-- Integrate the distributional time equation, including either endpoint.
The source has no prescribed representative at the endpoints. -/
theorem weak_integral {j : ℝ → ℝ} (hf : ContinuousOn f (Icc s t))
    (hj : IntegrableOn j (Ioo s t))
    (hw : ∀ η, TimeTest (Ioo s t) η → (∫ r, deriv η r * f r + η r * j r) = 0)
    (a b : ℝ) (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    f b - f a = ∫ r in Ioo a b, j r := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hst := hsa.trans_lt (hab.trans_le hbt)
  have hJ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr hj
  let P (r : ℝ) := ∫ x in s..r, j x
  have hac : AbsolutelyContinuousOnInterval P s t :=
    hJ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hcf : ContinuousOn f (uIcc s t) := by rwa [uIcc_of_le hst.le]
  have hz (η) (hη : TimeTest (Ioo s t) η) :
      (∫ r, deriv η r * (f - P) r) = 0 := by
    have he : AbsolutelyContinuousOnInterval η s t :=
      (hη.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
    have hp : (∫ r in s..t, deriv η r * P r + η r * j r) = 0 := by
      have h₁ : η s = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => (lt_irrefl s) (hη.2.2 h).1)
      have h₂ : η t = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => (lt_irrefl t) (hη.2.2 h).2)
      have hi := he.integral_deriv_mul_eq_sub hac
      rw [h₁, h₂, zero_mul, zero_mul, sub_zero] at hi
      refine Eq.trans (intervalIntegral.integral_congr_ae ?_) hi
      filter_upwards [hJ.ae_hasDerivAt_integral] with r hr hr'
      have hd : HasDerivAt P (j r) r := hr (uIoc_subset_uIcc hr') s left_mem_uIcc
      simp only [hd.deriv]
    have heq := (test_interval hst.le hη f j).trans (hw _ hη)
    have hF := (he.intervalIntegrable_deriv.mul_continuousOn hcf).add
      (hJ.continuousOn_mul he.continuousOn)
    have hP := (he.intervalIntegrable_deriv.mul_continuousOn hac.continuousOn).add
      (hJ.continuousOn_mul he.continuousOn)
    have h := intervalIntegral.integral_sub hF hP
    simp only [add_sub_add_right_eq_sub] at h
    rw [heq, hp, sub_zero] at h
    have he' := test_interval hst.le hη (f - P) (fun _ => 0)
    simp only [mul_zero, add_zero] at he'
    rw [← he']
    simpa only [Pi.sub_apply, mul_sub] using h
  have hP := hac.continuousOn
  rw [uIcc_of_le hst.le] at hP
  have he := zero_deriv_const hst (hf.sub hP) hz ⟨hsa,hab.le.trans hbt⟩ ⟨hsa.trans hab.le,hbt⟩
  have hi (r : ℝ) (hr : s ≤ r) (h : r ≤ t) : IntervalIntegrable j volume s r :=
    hJ.mono_set (by rw [uIcc_of_le hr, uIcc_of_le hst.le]; exact Icc_subset_Icc_right h)
  have hu : P b - P a = ∫ r in Ioo a b, j r := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_interval_sub_left (hi b (hsa.trans hab.le) hbt)
      (hi a hsa (hab.le.trans hbt))
  simp only [Pi.sub_apply] at he
  linarith

theorem weak_deriv (hf : ContinuousOn f (Icc s t)) (hg : ContinuousOn g (Icc s t))
    (hw : ∀ η, TimeTest (Ioo s t) η → (∫ r, deriv η r * f r + η r * g r) = 0)
    (hx : x ∈ Ioo s t) : HasDerivAt f (g x) x := by
  have hi : IntegrableOn g (Ioo s t) := hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hc := hg.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hj := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr
    (hi.mono_set (Ioo_subset_Ioo_right hx.2.le))
  have hd := intervalIntegral.integral_hasDerivAt_right hj
    ⟨Ioo s t, isOpen_Ioo.mem_nhds hx, hi.aestronglyMeasurable⟩ hc
  refine (hd.add_const (f s)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  simp only [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  exact (sub_eq_iff_eq_add.mp (weak_integral hf hi hw s y le_rfl hy.1.le hy.2.le))

end Finn.PlaneUnique
