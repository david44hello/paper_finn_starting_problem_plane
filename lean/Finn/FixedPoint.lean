-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

/-!
# The small fixed point for the start from rest (Section 5)

Adapted from The Formal Papers Authors, *Formal Papers*, Apache License 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Source file `PaperLib/Analysis/FixedPoint/Bilinear/Basic.lean` at
https://github.com/google-deepmind/formal-papers/tree/829bf655c57354b315b04986a4be2a6d4e7388a4

Upstream credits D. M. Ambrose, M. C. Lopes Filho and H. J. Nussenzveig Lopes,
*Improved regularity and analyticity of Cannone-Karch solutions of the
three-dimensional Navier-Stokes equations on the torus*, arXiv:2402.01038 (CC BY 4.0).

Modifications to the proof of `existsUnique_bilinearFixedPoint_of_bound` specialize
to real scalars, use the given bilinear estimate directly, and prove both existence
and uniqueness on the closed ball of radius `2 * e` for any datum bound `e`.
-/

@[expose] public section
namespace Finn.FixedPoint

/-- The contraction step in Section 5, with the minus sign in `-Λ(u ⊗ v)` absorbed
into `B`. Uniqueness is among solutions with norm at most `2 * e`. -/
theorem small_solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X →L[ℝ] X) (b : X) (C e : ℝ) (hc : 0 < C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (hb : ‖b‖ ≤ e) (hsmall : 4 * C * e < 1) :
    ∃! x : X, x = b + B x x ∧ ‖x‖ ≤ 2 * e := by
  have he : 0 ≤ e := (norm_nonneg b).trans hb
  let S := Metric.closedBall (0 : X) (2 * e)
  have bound (x : S) : ‖(x : X)‖ ≤ 2 * e := mem_closedBall_zero_iff.mp x.property
  have hmaps (x : S) : b + B x x ∈ S := by
    apply mem_closedBall_zero_iff.mpr
    have hx := bound x
    calc
      ‖b + B x x‖ ≤ ‖b‖ + ‖B x x‖ := norm_add_le _ _
      _ ≤ e + C * ‖(x : X)‖ * ‖(x : X)‖ := add_le_add hb (hB x x)
      _ ≤ e + C * (2 * e) * (2 * e) := by gcongr
      _ ≤ 2 * e := by linarith only [mul_le_mul_of_nonneg_right hsmall.le he]
  let T : S → S := fun x ↦ ⟨b + B x x, hmaps x⟩
  -- Expand the diagonal difference without assuming symmetry of B.
  have hdiff (x y : X) : ‖B x x - B y y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖ := by
    have hid : B x x - B y y = B (x - y) x + B y (x - y) := by
      rw [map_sub, map_sub]
      exact (sub_add_sub_cancel (B x x) (B y x) (B y y)).symm
    rw [hid]
    calc
      _ ≤ ‖B (x - y) x‖ + ‖B y (x - y)‖ := norm_add_le _ _
      _ ≤ C * ‖x - y‖ * ‖x‖ + C * ‖y‖ * ‖x - y‖ := add_le_add (hB _ _) (hB _ _)
      _ = C * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring
  have hT : ContractingWith ⟨4 * C * e, by positivity⟩ T := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (b + B x x) (b + B y y) ≤ 4 * C * e * dist (x : X) (y : X)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
    apply (hdiff x y).trans
    have hx := bound x
    have hy := bound y
    rw [show 4 * C * e = C * (2 * e + 2 * e) by ring]
    gcongr
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
  have : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let x := hT.fixedPoint T
  refine ⟨x, ⟨congrArg Subtype.val hT.fixedPoint_isFixedPt.symm, bound x⟩, ?_⟩
  rintro y ⟨hy, hy_le⟩
  let z : S := ⟨y, mem_closedBall_zero_iff.mpr hy_le⟩
  have hz : Function.IsFixedPt T z := Subtype.ext hy.symm
  exact congrArg Subtype.val (hT.fixedPoint_unique hz)

example : ∃! x : ℝ, x = 1 / 8 + x * x ∧ |x| ≤ 1 / 4 := by
  simpa only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs,
    show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num] using
    small_solution (ContinuousLinearMap.mul ℝ ℝ) (1 / 8) 1 (1 / 8) zero_lt_one
      (fun x y ↦ by simp [norm_mul]) (by norm_num [Real.norm_eq_abs]) (by norm_num)

end Finn.FixedPoint
