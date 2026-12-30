-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StreamBuild

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Finn.StreamBuild

open Vorticity FarSource

/-! Normalize the stream function by subtracting its annular average. -/

theorem exists_weight : ∃ ρ, Weight ρ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  exact ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.integral_normed⟩

variable {ψ : Scalar} {u : Field}

theorem normalize_local (hf : LocallyIntegrable ψ volume) :
    LocallyIntegrable (normalize ψ) volume :=
  hf.sub (locallyIntegrable_const (⨍ x, ψ x ∂dx annulus))

theorem normalize_zero (hf : LocallyIntegrable ψ volume) :
    (∫ y, normalize ψ y ∂dx annulus) = 0 := by
  let _ := finite_annulus
  have hi : Integrable ψ (dx annulus) :=
    (hf.integrableOn_isCompact (Geometry.isCompact_closedDisk (3/2))).mono_set
      (show annulus ⊆ Geometry.closedDisk (3/2) from fun _ hy => hy.2.le)
  unfold normalize
  rw [integral_sub hi (integrable_const _), integral_average, sub_self]

/-- A constant pairs to zero with each derivative of a compactly supported test. -/
theorem normalize_weak (hf : LocallyIntegrable ψ volume) (h : Weak u ψ) :
    Weak u (normalize ψ) := by
  intro i g hg
  let c := ⨍ x, ψ x ∂dx annulus
  have hc := (smooth_Dx hg.1 i).continuous
  have hk := hg.2.1.fderiv_apply ℝ (axis i)
  have hi : Integrable (fun y => ψ y * Dx i g y) :=
    hf.integrable_smul_right_of_hasCompactSupport hc hk
  have hj : Integrable (fun y => c * Dx i g y) :=
    (hc.integrable_of_hasCompactSupport hk).const_mul c
  have hz : (∫ y, c * Dx i g y) = 0 := by
    have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ => c) (g := g) (v := axis i) (μ := volume)
      (by simp) hj ((hg.1.continuous.integrable_of_hasCompactSupport hg.2.1).const_mul c)
      (fun _ _ => differentiableAt_const _) (fun y _ => hg.1.differentiable (by simp) y)
    simpa [Dx] using hp
  change (∫ y, (ψ y - c) * Dx i g y) = _
  simp_rw [sub_mul]
  rw [integral_sub hi hj, hz, sub_zero, h i g hg]

end Finn.StreamBuild
