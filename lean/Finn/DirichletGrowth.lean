-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Cluster
public import Finn.SmoothingSpace
public import Finn.VorticityCut

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Dirichlet

open Finn.Geometry Vorticity

/-! Section 5. The wake estimate controls the derivative on a ray with
quadratic parametrization. This gives the square-root growth of the
normalized stream without any regularity of a second derivative. -/

variable {Ω : Set Plane} {u : Field} {ψ : Scalar} {y : Plane}

theorem norm_le_radius (y : Plane) : ‖y‖ ≤ radius y := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg y.2)))
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg y.1)))

theorem partial_le (ψ : Scalar) (i : Fin 2) (y : Plane) :
    ‖Dx i ψ y‖ ≤ ‖streamVelocity ψ y‖ := by
  fin_cases i
  · simpa [streamVelocity] using PiLp.norm_apply_le (streamVelocity ψ y) 1
  · exact PiLp.norm_apply_le (streamVelocity ψ y) 0

theorem ray_slope (ψ : Scalar) (x y : Plane) :
    ‖fderiv ℝ ψ x y‖ ≤ 2 * ‖y‖ * ‖streamVelocity ψ x‖ := by
  have hy : y = y.1 • axis 0 + y.2 • axis 1 := by ext <;> simp [axis]
  calc
    _ = ‖y.1 • Dx 0 ψ x + y.2 • Dx 1 ψ x‖ := by
      conv => lhs; arg 1; arg 2; rw [hy]
      rw [map_add, map_smul, map_smul]
      rfl
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, two_mul, add_mul]
      exact add_le_add
        (mul_le_mul (norm_fst_le y) (partial_le ψ 0 x) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le y) (partial_le ψ 1 x) (norm_nonneg _) (norm_nonneg _))

theorem wake_uniform (hf : ∀ x, 2 < radius x → streamVelocity ψ x = u x)
    (hc : Continuous (streamVelocity ψ)) (hx : sizeX Ω u < ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, Real.sqrt ‖x‖ * ‖streamVelocity ψ x‖ ≤ M := by
  let m := (sizeX Ω u).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have h : eLpNormEssSup (fun x => wake x * ‖u x‖) (dx far) ≤ ENNReal.ofReal m :=
    eLpNormEssSup_le_eLpNorm_top.trans (le_add_self.trans
      (ENNReal.ofReal_toReal hx.ne).symm.le)
  have ha : ∀ᵐ x ∂dx far, wake x * ‖u x‖ ≤ m := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun x => wake x * ‖u x‖) (dx far)] with x hx'
    have hb := hx'.trans h
    rw [Real.eNorm_eq_ofReal_abs] at hb
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff hm).mp hb)
  have hc' : Continuous (fun x => Real.sqrt ‖x‖ * ‖streamVelocity ψ x‖) :=
    (continuous_norm.sqrt).mul hc.norm
  obtain ⟨B, hB⟩ := (isCompact_closedDisk 2).exists_bound_of_continuousOn hc'.continuousOn
  refine ⟨max B m, hm.trans (le_max_right _ _), fun x => ?_⟩
  rcases le_or_gt (radius x) 2 with hi | ho
  · exact ((le_abs_self _).trans (hB x hi)).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  by_contra! hn
  have hs : {z | m < Real.sqrt ‖z‖ * ‖streamVelocity ψ z‖} ∩ {z | 2 < radius z} ∈ 𝓝 x :=
    inter_mem (hc'.continuousAt.eventually (lt_mem_nhds hn))
      (continuous_radius.continuousAt.eventually (lt_mem_nhds ho))
  obtain ⟨z,hz,hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds volume hs).ne'
    (ae_restrict_of_ae_restrict_of_subset (fun z hz => show 2 ≤ radius z from le_of_lt hz.2) ha)
  have hw := Far.one_le_wake (le_of_lt hz.2)
  have hzw : Real.sqrt ‖z‖ ≤ wake z := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith, ?_⟩
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    apply max_le
    · exact (Real.sq_sqrt (abs_nonneg z.1)).symm.le.trans
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (abs_nonneg z.2)) 2)
    · exact (le_add_of_nonneg_left (Real.sqrt_nonneg |z.1|)).trans
        (show wake z ≤ wake z ^ 2 by nlinarith)
  rw [← hf z hz.2] at hz'
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_right hzw (norm_nonneg _)).trans hz')) hz.1

/-- The path t ↦ t² y cancels the possible inverse square root in the
velocity bound. In particular the proof works for a C¹ zero extension. -/
theorem stream_growth (hd : Differentiable ℝ ψ) (h0 : ψ 0 = 0)
    {M : ℝ} (hM : ∀ x, Real.sqrt ‖x‖ * ‖streamVelocity ψ x‖ ≤ M) (y : Plane) :
    ‖ψ y‖ ≤ 4 * M * Real.sqrt ‖y‖ := by
  let p : ℝ → Plane := fun t => t ^ 2 • y
  let q : ℝ → ℝ := fun t => fderiv ℝ ψ (p t) ((2 * t) • y)
  have hp (t : ℝ) : HasDerivAt p ((2*t) • y) t := by
    simpa using ((hasDerivAt_id' t).pow 2).smul_const y
  have hq (t : ℝ) : HasDerivAt (ψ ∘ p) (q t) t :=
    (hd _).hasFDerivAt.comp_hasDerivAt t (hp t)
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖q t‖ ≤ 4 * M * Real.sqrt ‖y‖ := by
    have ht0 := ht.1
    have he : Real.sqrt ‖p t‖ = t * Real.sqrt ‖y‖ := by
      rw [show p t = t^2 • y from rfl, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht0]
    unfold q
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * t)]
    refine (mul_le_mul_of_nonneg_left (ray_slope ψ (p t) y) (by positivity : 0 ≤ 2*t)).trans ?_
    calc
      _ = 4 * (Real.sqrt ‖p t‖ * ‖streamVelocity ψ (p t)‖) * Real.sqrt ‖y‖ := by
        rw [he]
        ring_nf
        rw [Real.sq_sqrt (norm_nonneg y)]
        ring
      _ ≤ _ := by gcongr; exact hM _
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hq t).hasDerivWithinAt) hb
  simpa [p, h0] using h

end Finn.Dirichlet
