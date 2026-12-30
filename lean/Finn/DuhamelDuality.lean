-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelIdentity
public import Finn.DuhamelOff
public import Finn.DuhamelStressOrbit
public import Finn.VolterraBuild
public import Finn.VolterraRestartStressBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelPair

open Window VolterraSpace VolterraBridge VolterraSelect

variable {K : Set Plane} {T : Evolution} {P : Projection}
    {a q s t : ℝ} {h : Speed} {F : Force}

theorem canonical [Fact (1 ≤ ENNReal.ofReal q)]
    (D : DuhamelColumn.Inputs K T P a q)
    (he : T.divergence = DuhamelStress.stress K (base T) P)
    (hh : MeasurableSpeed h) (hst : s < t) (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    T.divergence a h t s F =ᵐ[dx (exterior K a)] DuhamelStress.stress K T P a h t s F := by
  have D' : DuhamelColumn.Inputs K (base T) P a q :=
    ⟨D.scale,D.high,⟨D.laws.stokes,D.laws.helmholtz,D.laws.composition,D.laws.duality⟩,
      D.orbits, D.lag⟩
  rw [he]
  exact (DuhamelStress.stress_ae D' hh hst hf).trans
    (DuhamelStress.stress_ae D hh hst hf).symm

theorem outputs (S : VolterraTop.Laws K T P) (L : LowStokes K T P)
    (he : T.divergence = DuhamelStress.stress K (base T) P) :
    VolterraRestart.StressOutputs K T := by
  intro q hq a ha h hh s t hst F Ω hF
  let := exponent_fact (one_lt_two.trans_le hq)
  have D := DuhamelStressOrbit.inputs S L ha hq
  have hv := canonical D he hh hst hF
  obtain ⟨hm,hs⟩ := DuhamelStress.stress_outputs D hh hst hF
  refine ⟨hm.congr hv.symm,fun φ hφ => ?_⟩
  apply Eq.trans _ (hs φ hφ)
  apply integral_congr_ae
  filter_upwards [hv] with y hy
  rw [hy]

theorem diagonal (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (C : Compatible K T P) (H : VolterraTop.HighStokes K T P)
    (hi : Interior K T) (hl : LowRep K T P) (hr : VolterraTop.HighRep K T P)
    (he : T.divergence = DuhamelStress.stress K (base T) P) :
    DuhamelOff.Diagonal K T P := by
  intro a ha h hh s t hst q hq g Ω hg
  have hqp := Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)
  let := exponent_fact hqp.lt
  let := exponent_fact hqp.symm.lt
  have D := DuhamelStressOrbit.inputs (H.laws hs hp) C.lag ha hq
  have E := C.lag.inputs hs hp ha hqp.symm.lt (conj_le_two hq)
  constructor
  · intro b f hf _
    exact velocity D E hqp C.lag hl C.column (C.parts a ha) H hr hh b hst hg hf
  · intro F hf _
    rw [congr_left (canonical D he hh hst hf)]
    exact force D E hK hqp C.lag hi hl hh hst hg hf

/-- Both adjoint identities at every supported input and output exponent.
The only duality supplied is that of the zero-speed Stokes maps. -/
theorem duality (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (C : Compatible K T P) (H : VolterraTop.HighStokes K T P)
    (hi : Interior K T) (hl : LowRep K T P) (hr : VolterraTop.HighRep K T P)
    (he : T.divergence = DuhamelStress.stress K (base T) P) :
    Duality K T P :=
  DuhamelOff.duality hK hs hp C.lag hi hl (diagonal hK hs hp C H hi hl hr he)

end Finn.DuhamelPair
