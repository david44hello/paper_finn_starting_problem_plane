-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

abbrev Plane := ℝ × ℝ

def radius (y : Plane) : ℝ := Real.sqrt (y.1 ^ 2 + y.2 ^ 2)

def wake (y : Plane) : ℝ := Real.sqrt |y.1| + |y.2|

def kappa (y : Plane) : ℝ :=
  if 1/2 ≤ radius y then (wake y ^ 2)⁻¹ else (radius y)⁻¹

def bracket (y : Plane) (τ : ℝ) : ℝ := radius (y - (τ, 0)) + Real.sqrt τ

end Finn
