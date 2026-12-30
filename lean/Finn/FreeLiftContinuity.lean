-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Tested

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.FreeLift

open Finn.Weak Finn.Tested

open Finn.Adjoint

/-! Terminal continuity of the free pairing. The scaled Gaussian is a
fixed probability law, including at the zero-lag endpoint. -/

variable {E g : Field} {h : Speed} {s t τ : ℝ}

theorem continuous_speed {P : Trajectory} (hp : P.Admissible) : Continuous P.h := by
  rcases hp.2 with hone | ⟨b, hb, _⟩
  · rw [show (P.h : Speed) = fun _ => 1 from funext hone]
    exact continuous_const
  · simpa only [Function.comp_def, sub_add_cancel] using
      hb.1.comp (show Continuous (fun x : ℝ => x - b) by fun_prop)

def displacement (h : Speed) (t r : ℝ) : ℝ := ∫ u in r..t, h u

theorem continuous_displacement (hh : Continuous h) (t : ℝ) :
    Continuous (displacement h t) := by
  unfold displacement
  simp only [intervalIntegral.integral_symm t]
  exact (intervalIntegral.continuous_primitive hh.intervalIntegrable t).neg

theorem deriv_displacement (hh : Continuous h) (t r : ℝ) :
    HasDerivAt (displacement h t) (-h r) r :=
  intervalIntegral.integral_hasDerivAt_left (hh.intervalIntegrable _ _)
    (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt

/-- A scaling identity for the two-dimensional Gaussian law. -/
theorem rescale (hτ : 0 < τ) (f : Field) :
    (∫ z, f z ∂heatMeasure τ) = ∫ z, f (Real.sqrt τ • z) ∂heatMeasure 1 := by
  have hscale (z : Plane) : τ * heatDensity τ (Real.sqrt τ • z) = heatDensity 1 z := by
    have hsq : radius (Real.sqrt τ • z) ^ 2 = τ * radius z ^ 2 := by
      simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + z.2 ^ 2)]
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hτ.le, mul_add]
    unfold heatDensity
    rw [hsq, show -(τ * radius z ^ 2) / (4 * τ) = -(radius z ^ 2) / (4 * 1) by field_simp]
    field_simp
  rw [integral_heatMeasure hτ, integral_heatMeasure one_pos]
  have hc := Measure.integral_comp_smul_of_nonneg volume
    (fun z => heatDensity τ z • f z) (Real.sqrt τ) (hR := Real.sqrt_nonneg τ)
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane, Module.finrank_prod],
    Real.sq_sqrt hτ.le] at hc
  rw [← smul_inv_smul₀ hτ.ne' (∫ z, heatDensity τ z • f z), ← hc, ← integral_smul]
  simp_rw [smul_smul, hscale]

private def sample (g : Field) (h : Speed) (t : ℝ) (p : ℝ × Plane) (z : Plane) : Vec :=
  g ((displacement h t p.1, 0) - Real.sqrt (t-p.1) • z + p.2)

private theorem sample_eq (g : Field) (h : Speed) (hrt : s ≤ t) (y : Plane) :
    freeAdjoint h t (t-s) g y = ∫ z, sample g h t (s,y) z ∂heatMeasure 1 := by
  rcases hrt.eq_or_lt with he | hl
  · subst s
    let _ := probability_heatMeasure (τ := 1) one_pos
    simp [sample, displacement, freeAdjoint, show ((0, 0) : Plane) = 0 from rfl]
  · rw [freeAdjoint_eq_average (sub_pos.mpr hl), rescale (sub_pos.mpr hl), sub_sub_cancel]
    rfl

/-- Dominated convergence first in the fixed Gaussian variable and then in
the space variable against the integrable lift. No derivative at t is used. -/
theorem continuous_pairing (hh : Continuous h) (hE : Lift E) (hg : test g) (s t : ℝ) :
    ContinuousOn (fun r => dot E (freeAdjoint h t (t-r) g)) (Icc s t) := by
  let _ := probability_heatMeasure (τ := 1) one_pos
  obtain ⟨C,hC⟩ := hg.1.2.1.exists_bound_of_continuous hg.1.1.continuous
  let F := sample g h t
  have hc : Continuous (Function.uncurry F) := by
    have hd := continuous_displacement hh t
    exact hg.1.1.continuous.comp
      ((((hd.comp (continuous_fst.comp continuous_fst)).prodMk continuous_const).sub
        ((continuous_const.sub (continuous_fst.comp continuous_fst)).sqrt.smul
          continuous_snd)).add (continuous_snd.comp continuous_fst))
  let A := fun p => ∫ z, F p z ∂heatMeasure 1
  have ha : Continuous A :=
    continuous_of_dominated
      (fun p => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun p => ae_of_all _ fun _ => hC _) (integrable_const C)
      (ae_of_all _ fun _ => (hc.comp (continuous_id.prodMk continuous_const)))
  have hb (p : ℝ × Plane) : ‖A p‖ ≤ C := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const (μ := heatMeasure 1) C)
      (show (fun z => ‖F p z‖) ≤ᵐ[heatMeasure 1] fun _ => C from ae_of_all _ fun _ => hC _))
  have hd : Continuous (fun r => ∫ y, inner ℝ (E y) (A (r,y))) := by
    refine continuous_of_dominated (bound := fun y => ‖E y‖ * C)
      (fun r => (hE.1.continuous.inner (𝕜 := ℝ)
        (ha.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun r => ae_of_all _ fun y => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
      ((hE.1.continuous.integrable_of_hasCompactSupport hE.2.1).norm.mul_const _) ?_
    exact ae_of_all _ fun _ => continuous_const.inner
      (ha.comp (continuous_id.prodMk continuous_const))
  apply hd.continuousOn.congr
  intro r hr
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (inner ℝ (E y)) (sample_eq g h hr.2 y))

end Finn.FreeLift
