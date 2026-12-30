-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceFamilies

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RingDiv

open Vorticity

/-! Take the radial primitive of the angular mean, and an angular
primitive of the remainder. The Jacobian is included in the load.
The radial flux is cut to the radial support of the original load
when its total mass vanishes. -/

def radii : Set ℝ := Ioo 1 (3/2)
def angles : Set ℝ := Ioo (-Real.pi) Real.pi
def rect : Set Plane := radii ×ˢ angles
abbrev μ : Measure Plane := (volume.restrict radii).prod (volume.restrict angles)

def avg (F : Scalar) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in angles, F (r,θ)

def radial (F : Scalar) (r : ℝ) : ℝ :=
  ∫ s in Ioo 1 r, avg F s

def angular (F : Scalar) (p : Plane) : ℝ :=
  ∫ θ in Ioo (-Real.pi) p.2, F (p.1,θ) - avg F p.1

def load (f : Scalar) (p : Plane) : ℝ :=
  p.1 * f (polarCoord.symm p)

def vector (F : Scalar) (p : Plane) : Vec :=
  (radial F p.1 / p.1) • !₂[Real.cos p.2, Real.sin p.2] +
    angular F p • !₂[-Real.sin p.2, Real.cos p.2]

def solve (f : Scalar) : Field :=
  (annulus ∩ polarCoord.source).indicator (fun x => vector (load f) (polarCoord x))

def RectangleFormula : Prop :=
  ∀ F : Scalar, Integrable F μ → (∫ p, F p ∂μ) = 0 →
    ∀ g : Scalar, ContDiff ℝ 1 g →
    Integrable (fun p => F p * g p + (radial F p.1 * Dx 0 g p + angular F p * Dx 1 g p)) μ ∧
    (∫ p, F p * g p + (radial F p.1 * Dx 0 g p + angular F p * Dx 1 g p) ∂μ) = 0

def RectangleEstimate (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ F : Scalar, MemLp F q μ →
    MemLp (vector F) q μ ∧ eLpNorm (vector F) q μ ≤ C * eLpNorm F q μ

end Finn.RingDiv
