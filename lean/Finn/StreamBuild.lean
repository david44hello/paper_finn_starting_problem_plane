-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RingDivPlane

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StreamBuild

open FarSource Vorticity
open scoped ContDiff

/-- The normalization averages in the first Cartesian coordinate. -/
structure Weight (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  mass : (∫ x, ρ x) = 1

def primitive (u : Field) (p : Plane) : ℝ := ∫ x in (0:ℝ)..p.1, u (x,p.2) 1

def average (ρ : ℝ → ℝ) (f : Scalar) (y : ℝ) : ℝ :=
  ∫ x, ρ x * f (x,y)

def vertical (ρ : ℝ → ℝ) (u : Field) (y : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..y, average ρ (fun p => u p 0) z

def stream (ρ : ℝ → ℝ) (u : Field) (p : Plane) : ℝ :=
  primitive u p - average ρ (primitive u) p.2 - vertical ρ u p.2

def normalize (f : Scalar) (p : Plane) : ℝ := f p - ⨍ x, f x ∂dx annulus

/-- The two distributional derivative identities on the whole plane. -/
def Weak (u : Field) (ψ : Scalar) : Prop :=
  ∀ i g, SmoothTest univ g →
    (∫ y, ψ y * Dx i g y) = ∫ y, U (u y) i * g y

def mean (g : Scalar) (y : ℝ) : ℝ := ∫ x, g (x,y)
def centered (ρ : ℝ → ℝ) (g : Scalar) (p : Plane) :=
  g p - ρ p.1 * mean g p.2

def TestPrimitive : Prop :=
  ∀ ρ, Weight ρ → ∀ g, SmoothTest univ g →
    ∃ G, SmoothTest univ G ∧ Dx 0 G = centered ρ g

def DivParts : Prop :=
  ∀ u : Field, LocallyIntegrable u volume → ∀ ψ : Scalar,
  LocallyIntegrable ψ volume → Weak u ψ →
    ∀ f : Scalar, Integrable f → (∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) →
    ∀ B : Field, HasCompactSupport B → MemLp B ⊤ volume → DivPrimitive f B →
    HasCompactSupport f →
      Integrable (fun y => ψ y * f y) ∧
      (∫ y, ψ y * f y) = ∫ y, ∑ i, U (u y) i * B y i

def AnnularBound : Prop :=
  ∀ r : ℝ≥0∞, 1 < r → r < ⊤ → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ u : Field, LocallyIntegrable u volume → MemLp u r (dx annulus) →
      ∀ ψ : Scalar, LocallyIntegrable ψ volume → Weak u ψ →
        eLpNorm (normalize ψ) r (dx annulus) ≤ C * eLpNorm u r (dx annulus)

end Finn.StreamBuild
