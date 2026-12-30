-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StokesColumnProof
public import Finn.InteriorWindow
public import Finn.VolterraRestartStressFrozen
public import Finn.DuhamelDuality
public import Finn.VolterraTop

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

namespace FixedDomain.Data

/-- Estimates and qualitative operator laws. The scale dependence of
the Stokes family and projection is specified by their definitions.
All three consistency conditions use only zero-speed operators. -/
structure Valid (K : Set Plane) (D : Data) : Prop where
  estimates : DanShibata K D.stokes
  bound : ProjectionBound K D.project
  normal : ∀ p : ℝ, 1 < p → ∀ f, MemLp f (ENNReal.ofReal p) (dx Kᶜ) →
    Solenoidal Kᶜ (D.project f)
  body : Body K
  compose : Window.Composition K D.raw
  dual : Window.Duality K D.raw D.projection
  low : VolterraBridge.LowStokes K D.raw D.projection
  parts : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ q : ℝ, 1 < q → q ≤ 2 →
    VolterraSolenoidal.StokesParts K D.raw a q 0

theorem Valid.compatible {K : Set Plane} {D : Data} (H : D.Valid K) :
    VolterraSelect.Compatible K D.raw D.projection :=
  StokesColumnProof.compatible
    (StokesColumnProof.raw_laws H.body H.estimates H.bound H.normal H.compose H.dual) H.low H.parts

theorem lowStokes {K : Set Plane} {D : Data} (H : D.Valid K) :
    VolterraBridge.LowStokes K (D.evolution K) D.projection := by
  have e : VolterraSelect.base (D.evolution K) = VolterraSelect.base D.raw :=
    VolterraSelect.base_eq _ _ _
  have H' : VolterraBridge.LowStokes K (VolterraSelect.base (D.evolution K)) D.projection := by
    rw [e]
    exact ⟨H.compatible.lag.linear,H.compatible.lag.orbit,H.compatible.lag.lag⟩
  exact ⟨H'.linear,H'.orbit,H'.lag⟩

end FixedDomain.Data

/-- Assumptions for Lemma 2. We use a common velocity constructed
from single-domain Stokes data. Only the zero-speed maps enter
the additional regularity, composition and duality assumptions. -/
structure WindowInputs (K : Set Plane) (T : Evolution) (P : Window.Projection) : Prop where
  realization : ∃ D : FixedDomain.Data, D.Valid K ∧ T = D.evolution K ∧ P = D.projection
  stokes_restart : VolterraRestart.LowLaws K T P
  smooth : InteriorLift.StokesRegular K T P

namespace WindowInputs

variable {K : Set Plane} {T : Evolution} {P : Window.Projection} (op : WindowInputs K T P)
include op

theorem stokes (hK : Body K) : Window.Stokes K T := by
  obtain ⟨D,H,rfl,rfl⟩ := op.realization
  exact FixedDomain.uniform_stokes hK (D.stokesScaling K) H.estimates

theorem helmholtz (hK : Body K) : Window.Helmholtz K P := by
  obtain ⟨D,H,rfl,rfl⟩ := op.realization
  exact FixedDomain.uniform_projection (D.projectionScaling hK H.normal) H.bound

theorem stokes_low : VolterraBridge.LowStokes K T P := by
  obtain ⟨D,H,rfl,rfl⟩ := op.realization
  exact FixedDomain.Data.lowStokes H

theorem low : VolterraBridge.LowRep K T P := by
  obtain ⟨D,H,rfl,rfl⟩ := op.realization
  exact VolterraSelect.low H.compatible (D.lag K)

theorem high : VolterraTop.HighRep K T P := by
  obtain ⟨D,H,rfl,rfl⟩ := op.realization
  exact VolterraSelect.high H.compatible (D.lag K)

theorem compatible : VolterraSelect.Compatible K T P := by
  obtain ⟨D,H,rfl,rfl⟩ := op.realization
  have h : VolterraSelect.Compatible K (VolterraSelect.base (D.evolution K)) D.projection := by
    rw [FixedDomain.Data.evolution, VolterraSelect.base_eq]
    exact ⟨⟨H.compatible.lag.linear,H.compatible.lag.orbit,H.compatible.lag.lag⟩,
      H.compatible.column,H.compatible.parts⟩
  exact ⟨op.stokes_low,h.column,h.parts⟩

theorem stress_form : T.divergence = DuhamelStress.stress K (VolterraSelect.base T) P := by
  obtain ⟨D,_,rfl,rfl⟩ := op.realization
  exact VolterraSelect.stress_form _ _ _

theorem frozen (hK : Body K) : VolterraTop.Laws K T P := by
  obtain ⟨D,H,rfl,rfl⟩ := op.realization
  refine ⟨op.stokes hK,op.helmholtz hK,?_,?_⟩
  · rw [StokesColumnProof.frozen_eq_raw]; exact H.compose
  · rw [StokesColumnProof.frozen_eq_raw]; exact H.dual

theorem stokes_high (hK : Body K) : VolterraTop.HighStokes K T P :=
  VolterraRestart.highStokes op.stokes_low (op.frozen hK)

theorem interior (hK : Body K) : VolterraBridge.Interior K T := by
  obtain ⟨D,_,rfl,rfl⟩ := op.realization
  exact InteriorLift.interior (op.stokes hK) (op.helmholtz hK) op.stokes_low
    op.stokes_restart op.smooth (S := D.raw) rfl

theorem dual (hK : Body K) : Window.Duality K T P :=
  DuhamelPair.duality hK (op.stokes hK) (op.helmholtz hK) op.compatible
    (op.stokes_high hK) (op.interior hK) op.low op.high op.stress_form

theorem stress (hK : Body K) : VolterraRestart.StressOutputs K T :=
  DuhamelPair.outputs (op.frozen hK) op.stokes_low op.stress_form

theorem compose (hK : Body K) : Window.Composition K T :=
  VolterraRestart.composition hK (op.stokes hK) (op.helmholtz hK)
    op.stokes_low (op.interior hK) op.low op.stokes_restart (op.stokes_high hK) op.high
    (op.dual hK) (op.stress hK)

theorem initial : Adjoint.Diagonal K T := by
  obtain ⟨D,_,rfl,rfl⟩ := op.realization
  exact VolterraSelect.initial _ _ _

theorem project_test (hK : Body K) : Tested.ProjectionLaws K T P := by
  obtain ⟨D,H,rfl,rfl⟩ := op.realization
  exact D.projectionLaws K (op.stokes hK) (op.helmholtz hK) H.compatible op.stokes_restart

theorem projected : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t, s < t →
    ∀ f, MemLp f 4 (dx (exterior K a)) →
    T.projected a unitDrive t s f =ᵐ[dx (exterior K a)] T.forward a unitDrive t s (P a f) := by
  obtain ⟨D,_,rfl,rfl⟩ := op.realization
  exact fun _ _ _ _ _ _ _ => Filter.EventuallyEq.rfl

end WindowInputs
end Finn
