-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Schur
public import Finn.SpacetimeScale
public import Finn.HardyFinite

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-- Lemma 8, the one-dimensional Schur estimate including the singular
power integrals. The constants do not depend on the function. -/
theorem hardy_line :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ → ℝ, Measurable g → (∀ᵐ z : ℝ, 0 ≤ g z) →
    (∫⁻ x : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (Schur.hardyKernel (x, z) * g z)) ^ 2) ≤
      ENNReal.ofReal C * ∫⁻ z : ℝ, ENNReal.ofReal (g z ^ 2) := by
  obtain ⟨A, hA, row⟩ := rescale_hardy (-5/8) (-1/2)
    (hardy_power_finite _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨B, hB, col⟩ := rescale_hardy (-5/8) (-7/8)
    (hardy_power_finite _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [show (-5/8:ℝ) + -1/2 + 1 = -1/8 by norm_num] at row
  rw [show (-5/8:ℝ) + -7/8 + 1 = -1/2 by norm_num] at col
  refine ⟨A * B, mul_nonneg hA hB, fun g hg hg₀ =>
    Schur.hardyKernel_sq hA hB row ?_ hg hg₀⟩
  intro z hz
  rw [← col z hz]
  apply lintegral_congr
  intro x
  rw [abs_sub_comm x z, mul_comm]

end Finn
