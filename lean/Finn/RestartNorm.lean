-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestartNorm

/-- The three unit-window norm bounds used to restart the perturbation. -/
def Estimates (Ω : Set Plane) (w : Flow) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∃ t₀ : ℝ, ∀ s ≥ t₀, ∀ t : ℝ, t-s ∈ Ioc 0 1 →
    ∀ p q : ℝ≥0∞, ((p=4 ∧ q=4) ∨ (p=4 ∧ q=8) ∨ (p=8 ∧ q=⊤)) →
    ∀ M : ℝ, 0 ≤ M →
    (∀ r ∈ Ico s t, eLpNorm (w r) p (dx Ω) ≤ ENNReal.ofReal M) →
    eLpNorm (w t) q (dx Ω) ≤
      ENNReal.ofReal (B * decay (t-s) p.toReal q 0) * eLpNorm (w s) p (dx Ω) +
      (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * decay u p.toReal q (1/2))) *
        ENNReal.ofReal M +
      (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * decay u (p.toReal/2) q (1/2))) *
        ENNReal.ofReal (M^2)

end Finn.RestartNorm
