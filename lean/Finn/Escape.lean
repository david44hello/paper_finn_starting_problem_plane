-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

theorem escape (M : ℝ) (hM : 0 ≤ M) (u U : ℕ → Plane → ℝ)
    (hfar : ∀ n y, 2 ≤ radius y → wake y * |u n y - U n y| ≤ M)
    (hlocal : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ y, radius y ≤ R → |u n y - U n y| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, |u n y - U n y| < ε := by
  intro ε hε
  let A : ℝ := 1 + M / ε
  have hA : 0 < A :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hM hε.le)
  let R : ℝ := 2 + A ^ 2 + A
  have hR : 2 ≤ R := by
    dsimp [R]
    linarith [sq_nonneg A]
  have hRpos : 0 < R := by
    linarith
  have hbound : ∀ y : Plane, wake y ≤ A → radius y ≤ R := by
    intro y hy
    unfold wake at hy
    have hs : Real.sqrt |y.1| ≤ A := by
      linarith [abs_nonneg y.2]
    have h₁ : |y.1| ≤ A ^ 2 := by
      calc
        |y.1| = (Real.sqrt |y.1|) ^ 2 :=
          (Real.sq_sqrt (abs_nonneg y.1)).symm
        _ ≤ A ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    have h₂ : |y.2| ≤ A := by
      linarith [Real.sqrt_nonneg |y.1|]
    unfold radius
    calc
      Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤ |y.1| + |y.2| := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
        nlinarith only [sq_abs y.1, sq_abs y.2,
          mul_nonneg (abs_nonneg y.1) (abs_nonneg y.2)]
      _ ≤ A ^ 2 + A := add_le_add h₁ h₂
      _ ≤ R := by
        dsimp [R]
        linarith
  filter_upwards [hlocal R hRpos ε hε] with n hn
  intro y
  by_cases hy : radius y ≤ R
  · exact hn y hy
  · have hw : A < wake y :=
      lt_of_not_ge (fun h => hy (hbound y h))
    have hMA : M / ε < A := by
      dsimp [A]
      linarith
    have hlarge : M < wake y * ε :=
      (div_lt_iff₀ hε).mp (hMA.trans hw)
    have htail := hfar n y (hR.trans (lt_of_not_ge hy).le)
    by_contra h
    have hmul : wake y * ε ≤ wake y * |u n y - U n y| :=
      mul_le_mul_of_nonneg_left (le_of_not_gt h) (hA.trans hw).le
    exact (not_le_of_gt hlarge) (hmul.trans htail)

end Finn
