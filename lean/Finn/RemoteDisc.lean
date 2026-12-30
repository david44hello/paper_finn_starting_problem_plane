-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

theorem disc_absorption (C : ℝ) (hC : 0 < C) (D : ℝ → ℝ) (hD : ∀ R ≥ 4, 0 ≤ D R) :
    ∃ K : ℝ, 0 < K ∧ ∀ β Q J : ℝ, 0 ≤ β → 0 ≤ Q →
      J ≤ C * (β+Q)^2 →
      (∀ R ≥ 4, β ≤ D R * Q + (C/R) * (β+Q)) →
      β^2 + J ≤ K * Q^2 := by
  let R : ℝ := 4 + 2 * C
  have hR : 4 ≤ R := by
    dsimp [R]
    linarith
  have hRpos : 0 < R := by linarith
  have hDR : 0 ≤ D R := hD R hR
  have hCR : C / R ≤ 1 / 2 := by
    apply (div_le_iff₀ hRpos).2
    dsimp [R]
    linarith
  refine ⟨(2 * D R + 1)^2 + C * (2 * D R + 2)^2, by positivity, ?_⟩
  intro β Q J hβ hQ hJ hbound
  have hsum : 0 ≤ β + Q := add_nonneg hβ hQ
  have hstep : β ≤ D R * Q + (1 / 2) * (β + Q) := by
    exact (hbound R hR).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hCR hsum) _)
  have hb : β ≤ (2 * D R + 1) * Q := by
    linarith only [hstep]
  have hbq : β + Q ≤ (2 * D R + 2) * Q := by
    linarith only [hb]
  calc
    β^2 + J ≤ β^2 + C * (β + Q)^2 := by
      exact add_le_add le_rfl hJ
    _ ≤ ((2 * D R + 1) * Q)^2 + C * ((2 * D R + 2) * Q)^2 := by
      exact add_le_add (pow_le_pow_left₀ hβ hb 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum hbq 2) hC.le)
    _ = ((2 * D R + 1)^2 + C * (2 * D R + 2)^2) * Q^2 := by
      ring

end Finn
