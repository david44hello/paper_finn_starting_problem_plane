-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TimeKernel
public import Finn.Convolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-- Lemma 4, the three estimates for the wake. -/
theorem lemma4 :
    (∀ j : ℕ, j ≤ 1 → ∀ w : Plane, 1/2 ≤ radius w →
      (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((bracket w τ ^ (2+j))⁻¹)) ≤
        ENNReal.ofReal (128 * (wake w ^ (1+j))⁻¹)) ∧
    (∀ w : Plane, 0 < radius w → radius w ≤ 1 →
      (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((bracket w τ ^ 3)⁻¹)) ≤
        ENNReal.ofReal (3 * (radius w)⁻¹)) ∧
    (∀ j : ℕ, j ≤ 1 → ∀ y : Plane, 2 ≤ radius y →
      (∫⁻ τ in Ioi (0 : ℝ), ⨆ z ∈ {z : Plane | radius z ≤ 2 ∧ 1/2 ≤ radius (y-z)},
        ENNReal.ofReal ((bracket (y-z) τ ^ (2+j))⁻¹)) ≤
        ENNReal.ofReal (5488 * (wake y ^ (1+j))⁻¹)) ∧
    (∀ y : Plane, 2 ≤ radius y →
      (∫⁻ z : Plane in {z | 2 ≤ radius z},
        ENNReal.ofReal (kappa (y-z) * (wake z ^ 2)⁻¹)) ≤
        ENNReal.ofReal (1536 / wake y)) :=
  ⟨fun _ hj _ hw => TimeKernel.lintegral_bracket_large hj hw,
   fun _ h h' => TimeKernel.lintegral_bracket_small h h',
   fun _ hj _ hy => TimeKernel.lintegral_iSup_bracket hj hy, kernel_convolution⟩

end Finn
