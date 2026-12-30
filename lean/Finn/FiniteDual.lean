-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteDual


open scoped ContDiff
open Finn.Finite EnergyTest
variable {Ω : Set Plane} {k : ℝ} {h : Speed} {φ ψ u b c e : Flow} {F G : Stress}

/-! The range of the adjoint tests need not be closed. Project onto
the closed subspace of velocity-gradient triples, extend the load as a
bounded functional, then take its Hilbert representative. -/

section Abstract

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [AddCommGroup L] [Module ℝ L]

private theorem factor (A : L →ₗ[ℝ] H) (f : L →ₗ[ℝ] ℝ) (C : ℝ)
    (hb : ∀ u, ‖f u‖ ≤ C * ‖A u‖) :
    ∃ x : H, ∀ u, inner ℝ x (A u) = f u := by
  obtain ⟨R,hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hr (v : LinearMap.range A) : A (R v) = v := by
    exact congrArg Subtype.val (LinearMap.congr_fun hR v)
  let g := (f.comp R).mkContinuous C (fun v => by
    rw [LinearMap.comp_apply]
    exact (hb (R v)).trans_eq (by rw [hr]; rfl))
  obtain ⟨G,hG,_⟩ := exists_extension_norm_eq (LinearMap.range A) g
  refine ⟨(InnerProductSpace.toDual ℝ H).symm G, fun u => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have hv := hG (A.rangeRestrict u)
  change G (A u) = f (R (A.rangeRestrict u)) at hv
  rw [hv, ← sub_eq_zero, ← map_sub]
  apply norm_le_zero_iff.mp
  refine (hb _).trans ?_
  rw [map_sub,hr]
  change C * ‖A u - A u‖ ≤ 0
  simp

theorem solve (J A : L →ₗ[ℝ] H) (y : H) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ v, ∃ w ∈ LinearMap.range J, ‖w‖ ≤ C * ‖J v‖ ∧
      ‖J v‖ ^ 2 ≤ 2 * (-inner ℝ w (A v))) :
    ∃ x ∈ closure (LinearMap.range J : Set H), ∀ v, inner ℝ x (A v) = inner ℝ y (J v) := by
  let S := (LinearMap.range J).topologicalClosure
  let : CompleteSpace S := (LinearMap.range J).isClosed_topologicalClosure.completeSpace_coe
  let B := S.orthogonalProjectionOnto.toLinearMap.comp A
  have eq (v) (w : S) : inner ℝ w (B v) = inner ℝ (w : H) (A v) :=
    S.inner_orthogonalProjectionOnto_eq_of_mem_left w (A v)
  have h (v : L) : ‖J v‖ ≤ (2*C) * ‖B v‖ := by
    obtain ⟨w,hw,hn,he⟩ := hb v
    let W : S := ⟨w,subset_closure hw⟩
    have hi : -inner ℝ w (A v) ≤ C * ‖J v‖ * ‖B v‖ := by
      rw [← eq v W]
      exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
    by_cases hj : J v = 0
    · rw [hj,norm_zero]; positivity
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hj)
    nlinarith only [he,hi]
  let f := (InnerProductSpace.toDual ℝ H y).toLinearMap.comp J
  obtain ⟨x,hx⟩ := factor B f (‖y‖ * (2*C)) fun v =>
    (norm_inner_le_norm y (J v)).trans ((mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)
  exact ⟨x.val,x.property,fun v => (eq v x).symm.trans (hx v)⟩

end Abstract
end Finn.FiniteDual
