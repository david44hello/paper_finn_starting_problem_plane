-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Profile
public import Finn.HardyCoefficients

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.KernelSpace

open HardyCoefficients

/-- The positive spacetime convolution from Lemma 8, before the pointwise
estimate on the Oseen tensor is applied. -/
theorem mass_majorant :
    ∃ B : ℝ, 0 < B ∧ ∀ f : Profile, Measurable f → mass f < ⊤ →
      mass (majorant f) ≤ ENNReal.ofReal B * mass f := by
  obtain ⟨C, hC, hcoef⟩ := coefficients
  obtain ⟨D, hD, hbound⟩ := FullSchur.dominated
  refine ⟨C^2 * D + 1, by positivity, ?_⟩
  intro f hf hfin
  have hg : (∫⁻ z, sectionNorm f z ^ 2) < ⊤ := by rwa [mass_eq]
  have h := hbound (sectionNorm f) (measurable_sectionNorm hf) hg
    (sectionNorm (convolution wt ker f)) (ENNReal.ofReal C)
    (apply_young hf wt ker measurable_wt measurable_ker hcoef)
  rw [mass_eq, mass_eq, ← ENNReal.ofReal_pow hC.le, ← ENNReal.ofReal_mul (sq_nonneg C)] at h
  exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)

end Finn.KernelSpace
