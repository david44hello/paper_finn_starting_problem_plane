-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StokesStressChoice
public import Finn.StokesStressBound
public import Finn.StokesStressClose

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ClassicalData

open FixedDomain

variable {K : Set Plane} {D : Data}

/-- The same raw velocity data yield all the stress maps at once. -/
theorem complete_fixed (H : Symmetric K D) : Fixed K (completed K D) := by
  have L : VolterraBridge.LowStokes K (completed K D).raw (completed K D).projection :=
    ⟨H.low.linear,H.low.orbit,H.low.lag⟩
  have hr : VolterraRestart.LowLaws K (completed K D).raw (completed K D).projection := by
    intro a ha q hq hq'
    have h := H.restart a ha q hq hq'
    exact ⟨h.solenoidal,h.semigroup,h.projected⟩
  have h₀ : Velocity K (completed K D) :=
    ⟨⟨H.body,H.estimates,H.bound,H.normal,L,hr,H.parts⟩,H.interior,H.extension,H.velocity⟩
  refine ⟨⟨h₀,H.hilbert⟩,?_⟩
  intro a ha s t hst q hq
  have ht := sub_pos.mpr hst
  obtain ⟨R,hR⟩ := StokesStressClose.close H ha ht hq
    (StokesStressBound.bound H ha ht hq)
  exact chosen (D := D) (s := s) (t := t) H ha hst hq (R := R) hR

def seed (S : FixedDomain.Semigroup) (P : Field → Field) : Data := ⟨S,P,0⟩

def build (K : Set Plane) (S : FixedDomain.Semigroup) (P : Field → Field) : Data :=
  completed K (seed S P)

end Finn.ClassicalData
