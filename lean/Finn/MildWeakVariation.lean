-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! A time-dependent solenoidal test and all its partial derivatives
can serve as frozen spatial tests. Control the variation in the dual
of L⁴, including the error after subtracting the first derivative. -/

variable {Ω : Set Plane} {I : Set ℝ} {φ ψ : Flow}

private theorem dir_comm (h : Smooth Ω I φ) (hψ : Smooth Ω I ψ) (v : ℝ × Plane)
    (he : ∀ p : ℝ × Plane, ψ p.1 p.2 = fderiv ℝ (Function.uncurry φ) p v)
    (i : Fin 2) (p : ℝ × Plane) :
    Dx i (ψ p.1) p.2 = fderiv ℝ (Function.uncurry (space i φ)) p v := by
  have hd := (h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  change space i ψ p.1 p.2 = _
  rw [space_dir hψ, show Function.uncurry ψ = _ from funext he,
    show Function.uncurry (space i φ) = _ from funext (space_dir h i)]
  simp [fderiv_clm_apply (hd p) (differentiableAt_const _),
    (h.smooth.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) (0,axis i) v]

private theorem test_dir (hφ : Test Ω I φ) (hψ : Smooth Ω I ψ) (v : ℝ × Plane)
    (he : ∀ p : ℝ × Plane, ψ p.1 p.2 = fderiv ℝ (Function.uncurry φ) p v) : Test Ω I ψ := by
  refine ⟨hψ.smooth,hψ.compact,hψ.supp,?_⟩
  intro t y
  let p := (t,y)
  let A (i : Fin 2) (q : ℝ × Plane) := space i φ q.1 q.2 i
  have h := smooth_of_test hφ
  have ha (i : Fin 2) : HasFDerivAt (A i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (Function.uncurry (space i φ)) p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
      ((h.space i).smooth.differentiable (by simp) p).hasFDerivAt
  have hz : (∑ i, A i) = 0 := by
    ext q
    simpa only [Finset.sum_apply, Pi.zero_apply, A, space, divV] using hφ.2.2.2 q.1 q.2
  have hd := (HasFDerivAt.sum (u := Finset.univ) (fun i _ => ha i)).fderiv
  rw [hz, fderiv_zero, Pi.zero_apply] at hd
  have H := congrArg (fun L : (ℝ × Plane) →L[ℝ] ℝ => L v) hd.symm
  rw [Fin.sum_univ_two] at H
  change divV (ψ p.1) p.2 = 0
  rw [divV, Fin.sum_univ_two, dir_comm h hψ v he, dir_comm h hψ v he]
  exact H

theorem time_test (hφ : Test Ω I φ) : Test Ω I (time φ) :=
  test_dir hφ (smooth_of_test hφ).time _ (time_dir (smooth_of_test hφ))

theorem space_test (hφ : Test Ω I φ) (i : Fin 2) : Test Ω I (space i φ) :=
  test_dir hφ ((smooth_of_test hφ).space i) _ (space_dir (smooth_of_test hφ) i)

def remainder (φ : Flow) (t u : ℝ) : Field :=
  (u-t)⁻¹ • (φ u - φ t) - time φ t

private theorem time_lipschitz (h : Smooth Ω I φ) :
    ∃ L : ℝ≥0, ∀ t u y, ‖φ u y - φ t y‖ ≤ L * ‖u - t‖ := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.compact h.smooth (by simp)
  refine ⟨L, fun t u y => ?_⟩
  simpa [Function.uncurry, Prod.dist_eq, dist_eq_norm] using hL.dist_le_mul (u,y) (t,y)

private theorem slope_bound (h : Smooth Ω I φ) :
    ∃ L : ℝ≥0, ∀ t u, u ≠ t → ∀ y, ‖remainder φ t u y‖ ≤ L * ‖u-t‖ := by
  obtain ⟨L,hL⟩ := time_lipschitz h.time
  refine ⟨L,fun t u hu y => ?_⟩
  let F := fun x => φ x y - (x-t) • time φ t y
  have hd (x : ℝ) : HasDerivAt F (time φ x y - time φ t y) x := by
    have hx : ContDiff ℝ ∞ (fun z => φ z y) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
    simpa only [one_smul, time] using! (hx.differentiable (by simp) x).hasDerivAt.sub
      (((hasDerivAt_id' x).sub_const t).smul_const (time φ t y))
  have hb (x : ℝ) (hx : x ∈ uIcc t u) : ‖deriv F x‖ ≤ L * ‖u-t‖ := by
    rw [(hd x).deriv]
    refine (hL t x y).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    simpa only [dist_comm t, dist_eq_norm] using Real.dist_left_le_of_mem_uIcc hx
  have hm := (convex_uIcc t u).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt) hb left_mem_uIcc right_mem_uIcc
  have he : remainder φ t u y = (u-t)⁻¹ • (F u - F t) := by
    simp only [F, sub_self, zero_smul, sub_zero, remainder, Pi.sub_apply, Pi.smul_apply]
    rw [sub_right_comm (φ u y), smul_sub _ (φ u y - φ t y), inv_smul_smul₀ (sub_ne_zero.mpr hu)]
  rw [he, norm_smul, norm_inv]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hu))).mpr
    (hm.trans_eq (mul_comm _ _))

private theorem variation_bound (h : Smooth Ω I φ) {V : Flow} {L : ℝ≥0}
    (hc : ∀ u, Continuous (V u)) (hz : ∀ u y, (∀ t, φ t y = 0) → V u y = 0)
    (t : ℝ) (hl : ∀ u, u ≠ t → ∀ y, ‖V u y‖ ≤ L * ‖u-t‖) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u, u ≠ t →
      eLpNorm (V u) (4/3) (dx Ω) ≤ ‖u-t‖ₑ * C := by
  let S := Prod.snd '' tsupport (Function.uncurry φ)
  have hs : IsCompact S := h.compact.image continuous_snd
  have hi := memLp_indicator_const (μ := volume) (4/3) hs.measurableSet.nullMeasurableSet
    (L : ℝ) (.inr hs.measure_lt_top.ne)
  refine ⟨_,hi.eLpNorm_lt_top,fun u hu => ?_⟩
  rw [← eLpNorm_const_smul]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (eLpNorm_mono (hc u).aestronglyMeasurable ?_)
  intro y
  by_cases hy : y ∈ S
  · rw [Pi.smul_apply, indicator_of_mem hy, norm_smul, Real.norm_of_nonneg L.coe_nonneg, mul_comm]
    exact hl u hu y
  · have hm (x : ℝ) : φ x y = 0 :=
      image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) (x := (x,y))
        (fun he => hy ⟨(x,y),he,rfl⟩)
    rw [hz u y hm, norm_zero]
    exact norm_nonneg _

theorem increment (h : Smooth Ω I φ) (t : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u, u ≠ t →
      eLpNorm (φ u - φ t) (4/3) (dx Ω) ≤ ‖u-t‖ₑ * C := by
  obtain ⟨L,hL⟩ := time_lipschitz h
  exact variation_bound h (V := fun u => φ u - φ t)
    (fun u => (h.probe.smooth u).continuous.sub (h.probe.smooth t).continuous)
    (fun _ _ he => by simp [he]) t (fun u _ => hL t u)

theorem first_order (h : Smooth Ω I φ) (t : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u, u ≠ t →
      eLpNorm (remainder φ t u) (4/3) (dx Ω) ≤ ‖u-t‖ₑ * C := by
  obtain ⟨L,hL⟩ := slope_bound h
  refine variation_bound h (V := remainder φ t) ?_ ?_ t (hL t)
  · exact fun u => (((h.probe.smooth u).continuous.sub
      (h.probe.smooth t).continuous).const_smul _).sub (h.time.probe.smooth t).continuous
  · intro u y he
    simp [remainder,time,he]

end Finn.MildWeak
