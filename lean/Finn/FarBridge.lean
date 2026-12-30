-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSource
public import Finn.Representation
public import Finn.RepresentationFinite

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FarBridge

open Vorticity FarSource Finn.Representation

/-! The inputs still needed for Lemma 5. The stream and divergence
operators act on fixed spatial domains. The finite-interval vector identity concerns
the very coefficients in the tested pressure-free equation, before any
estimate on their convolutions. -/

def MomentumLaw (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ P : Trajectory, P.Solution K T E → Momentum (exterior K P.a) P.I P.h P.v P.F

def FiniteLaw (K : Set Plane) (T : Evolution) (E : Field)
    (L : PlaneStreams 4 6) (b : Bogovskii 3) (J : Kernels) : Prop :=
  ∀ ζ ρ : Scalar, ∀ S : ℝ≥0∞, S < ⊤ → ∀ P : Trajectory, P.Solution K T E →
    (∀ t, P.annulus t < ⊤) →
    let ψ := linearStream L K E P
    let B := primitive b ζ ρ P.h P.v P.F
    LinearResult K T E P ζ ρ ψ B S → FiniteFormula K P ζ ρ ψ B J

structure Inputs (K : Set Plane) (T : Evolution) (E : Field) : Prop where
  momentum : MomentumLaw K T E
  vector : ∃ (L : PlaneStreams 4 6) (b : Bogovskii 3) (J : Kernels) (C : ℝ≥0∞),
    J.Bounds C ∧ FiniteLaw K T E L b J

variable {K : Set Plane} {T : Evolution} {E : Field} {Q : Window.Projection}

theorem majorization (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K Q) (hid : Smoothing.Projected K T Q) (h : Inputs K T E) :
    Far.Majorization K T E := by
  obtain ⟨L,b,J,C,hJ,hv⟩ := h.vector
  obtain ⟨ζ,ρ,S,_,hs⟩ := FarSource.linear hK hE hw hp hid L b
  apply Representation.majorization hK
  refine ⟨ENNReal.ofReal S,C,ENNReal.ofReal_lt_top,hJ.finite,?_⟩
  intro P hP
  obtain ⟨ha,hr⟩ := hs P hP (h.momentum P hP)
  have ht := hv ζ ρ _ ENNReal.ofReal_lt_top P hP ha hr
  have hu := FiniteFormula.toVectorFormula ht hK hP hJ hr ENNReal.ofReal_lt_top ha
  exact ⟨ζ,ρ,_,_,hr.toSystem,hu.formula hJ hr.toSystem⟩

theorem estimate (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K Q) (hid : Smoothing.Projected K T Q) (h : Inputs K T E) :
    FarEstimate K T E :=
  Finn.lemma5 hK (majorization hK hE hw hp hid h)

end Finn.FarBridge
