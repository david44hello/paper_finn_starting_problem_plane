-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Finn.Capacity

/-! Direct comparison for Lemma 3 on a bounded time interval. -/

/-- The bounded part lives on the disk. Only the annulus pays for derivatives
of the logarithmic cutoff. The constant in the estimates is kept separate. -/
def profile (a : ℝ) (y : Plane) : ℝ :=
  (if radius y ≤ Real.sqrt a then 1 else 0) +
    (if a ≤ radius y ∧ radius y ≤ Real.sqrt a then
      (radius y * Real.log (1 / a))⁻¹ else 0)

def mass (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : Plane, (ENNReal.ofReal (profile a y)) ^ 2

/-- Purely spatial logarithmic capacity calculation for the unit profile. -/
def SmallMass : Prop := Tendsto mass (𝓝[>] 0) (𝓝 0)

end Finn.Capacity
