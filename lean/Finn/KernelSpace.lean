-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.KernelSpace

/-- A nonnegative spacetime profile, with coordinates ordered longitudinal,
temporal, transverse. -/
abbrev Profile := ℝ × ℝ × ℝ → ℝ≥0∞

def mass (f : Profile) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ∫⁻ t : ℝ, ∫⁻ y : ℝ, f (x,t,y) ^ 2

def majorant (f : Profile) : Profile := fun (x,t,y) =>
  ENNReal.ofReal ((wake (x,y))⁻¹) *
    ∫⁻ z : ℝ, ∫⁻ τ in Ioi (0:ℝ), ∫⁻ w : ℝ,
      ENNReal.ofReal ((bracket (x-z,y-w) τ ^ 3)⁻¹) * f (z,t-τ,w)

def reorder (F : ℝ → Plane → ℝ≥0∞) : Profile := fun (x,t,y) => F t (x,y)

end Finn.KernelSpace
