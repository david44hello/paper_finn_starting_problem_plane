-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Far
public import Finn.FarSourceCoefficients
public import Finn.ShiftDrift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open Vorticity

/-! Positive whole-plane representation in Lemma 5. The two time-dependent
annular terms use the corrected coefficients of the tested curl equation.
The stress term is a single convolution on the exterior, with the bounded
cutoff retained in the source. -/

/-- Norm of the difference of the planar Biot–Savart kernels at y-z and y,
omitting the normalization. The subtraction uses the zero mean of q'. -/
def localized (f : Scalar) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (radius z / (radius y * radius (y-z))) * ‖f z‖ₑ

/-- Actual transport distance, measured backwards from the observation. -/
def distance (h : Speed) (t τ : ℝ) : ℝ := ∫ s in t-τ..t, h s

def kernel (n : ℕ) (τ d : ℝ) (w : Plane) : ℝ :=
  ((radius (w - (d,0)) + Real.sqrt τ) ^ n)⁻¹

def history (h : Speed) (t : ℝ) (n : ℕ) (Ω : Set Plane) (f : ℝ → Scalar)
    (y : Plane) : ℝ≥0∞ :=
  ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ z, ENNReal.ofReal (kernel n τ (distance h t τ) (y-z)) *
    ‖f (t-τ) z‖ₑ ∂dx Ω

def stressSize (F : Stress) (s : ℝ) (z : Plane) := matrixSize (F s z)

/-- The only pointwise input. No separation, time decay, wake estimate,
or spatial norm bound has yet been applied to the convolutions. -/
def Formula (K : Set Plane) (P : Trajectory) (ζ ρ : Scalar) (ψ : ℝ → Scalar)
    (B : Flow) (C : ℝ≥0∞) : Prop :=
  ∀ t ∈ P.I, ∀ᵐ y ∂dx far, ‖P.v t y‖ₑ ≤ C * (
    localized (q' ζ ρ P.v ψ t) y +
    (∑ i, history P.h t 2 univ (b₁' ζ ρ P.h P.v P.F ψ B i) y) +
    (∑ i, ∑ j, history P.h t 3 univ (b₂' ζ ρ P.v ψ i j) y) +
    history P.h t 3 (exterior K P.a) (stressSize (cutForce ζ P.F)) y)

/-- Uniform constants and the source system for the very coefficients
appearing in the representation. -/
def Input (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∃ S C : ℝ≥0∞, S < ⊤ ∧ C < ⊤ ∧ ∀ P : Trajectory, P.Solution K T E →
    ∃ ζ ρ ψ B, FarSource.System P.I ζ ρ P.h P.v P.F ψ B 3 6 S ∧ Formula K P ζ ρ ψ B C

end Finn.Representation
