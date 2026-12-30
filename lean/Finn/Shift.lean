-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

theorem shift_bound (y : Plane) (τ D : ℝ) (_hτ : 0 < τ) (hD : 0 ≤ τ - D)
    (hD' : τ - D ≤ min 1 τ) :
    (1/2 : ℝ) * bracket y τ ≤ bracket y D - Real.sqrt D + Real.sqrt τ := by
  have h₁ : τ - D ≤ 1 := hD'.trans (min_le_left _ _)
  have h₂ : τ - D ≤ τ := hD'.trans (min_le_right _ _)
  have hshift : τ - D ≤ Real.sqrt τ := by
    rw [← Real.sqrt_sq hD]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hD]
  have hr : 0 ≤ radius (y - (D, 0)) := Real.sqrt_nonneg _
  have hrsq : radius (y - (D, 0)) ^ 2 =
      (y.1 - D) ^ 2 + (y.2 - 0) ^ 2 := by
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hx : -(y.1 - D) ≤ radius (y - (D, 0)) := by
    calc
      -(y.1 - D) ≤ |y.1 - D| := neg_le_abs _
      _ = Real.sqrt ((y.1 - D) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((y.1 - D) ^ 2 + (y.2 - 0) ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      _ = radius (y - (D, 0)) := rfl
  have htri : radius (y - (τ, 0)) ≤ radius (y - (D, 0)) + (τ - D) := by
    change Real.sqrt ((y.1 - τ) ^ 2 + (y.2 - 0) ^ 2) ≤
      radius (y - (D, 0)) + (τ - D)
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg hr hD, ?_⟩
    nlinarith only [hrsq, mul_le_mul_of_nonneg_right hx hD]
  unfold bracket
  linarith only [htri, hshift, hr]

end Finn
