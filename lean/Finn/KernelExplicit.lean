-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationDerivatives
public import Finn.HardyLp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

open KernelSpace
open Finn.Representation.Oseen

/-- Lemma 8 for the explicit regularized inverse-curl kernel. The column
contraction uses the Hessian coefficients of curl div. This also checks
the Gaussian normalization, divergence, and both differentiations. -/
theorem lemma8_explicit :
    (∀ τ > (0:ℝ), ∀ x : Plane, divV (Representation.Oseen.regularized τ) x = 0 ∧
      Dx 0 (Representation.Oseen.regularized τ) x 1 -
        Dx 1 (Representation.Oseen.regularized τ) x 0 = Adjoint.heatDensity τ x) ∧
    ∃ L : HeatKernel, ProjectedKernelBound L 2816 ∧
      (∀ τ > (0:ℝ), ∀ x F, L τ x F = ∑ i, ∑ j, Vorticity.A F i j •
        Dx j (Dx i (Representation.Oseen.regularized τ)) x) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ h, Start h → ∀ f : Stress,
        MemLp (Function.uncurry f) 2 volume →
        ExistsPotential h L f ∧
        MemLp (Function.uncurry fun t y => (wake y)⁻¹ • potential h L f t y) 2 volume ∧
        eLpNorm (Function.uncurry fun t y => (wake y)⁻¹ • potential h L f t y) 2 volume ≤
          ENNReal.ofReal A * eLpNorm (Function.uncurry f) 2 volume := by
  obtain ⟨A,hA,hw⟩ := lemma8_eLpNorm 2816 (by norm_num)
  refine ⟨fun τ hτ x => ⟨div_regularized τ x, curl_regularized hτ x⟩,
    divergence,projected,?_,A,hA,fun h hh => hw h hh divergence projected⟩
  intro τ _ x F
  simp only [dx_regularized, dx_first]
  rfl

end Finn
