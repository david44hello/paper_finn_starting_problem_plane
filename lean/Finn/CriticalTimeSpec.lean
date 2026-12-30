-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn.CriticalTime

/-- Short-time pointwise control under a critical Volterra inequality and finite
fourth-power integral, with no time continuity hypothesis. -/
def Control : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ δ η C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧ 1 ≤ C ∧
    ∀ s b : ℝ, s ≤ b → b - s ≤ δ →
    ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioo s b)) →
      (∫⁻ t in Ioo s b, (f t) ^ 4) < ⊤ →
      f s ≤ ENNReal.ofReal η →
      (∀ t ∈ Ioc s b, f t ≤ ENNReal.ofReal B * f s +
        ∫⁻ r in Ioo s t, ENNReal.ofReal (B * (t - r) ^ (-(1/2 : ℝ))) * f r +
          ENNReal.ofReal (B * (t - r) ^ (-(3/4 : ℝ))) * (f r) ^ 2) →
      ∀ t ∈ Icc s b, f t ≤ ENNReal.ofReal C * f s

end Finn.CriticalTime
