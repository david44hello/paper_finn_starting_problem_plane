-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TraceEnergy
public import Finn.TraceNormal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

open EnergyTest TraceEnergy

/-- Lemma 9 with the initial condition imposed in the weak equation.
The time bound and the divergence and trace conditions are required
only almost everywhere. The proof recovers the representative. -/
theorem lemma9_weak {K : Set Plane} (hK : Body K) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Start h → ∀ T > 0,
    let Ω := exterior K a
    ∀ f F u, WeakData Ω T h f F u →
      localMass Ω u T + wakeMass u T ≤ ENNReal.ofReal C * inputMass Ω f F T := by
  obtain ⟨C,hC,h⟩ := lemma9 hK
  refine ⟨C,hC,?_⟩
  intro a ha d hd T hT Ω f F u H
  obtain ⟨hf,hF,hu,⟨M,hM,hb⟩,⟨G,hG,hg⟩,hi⟩ := H
  have ho : IsOpen Ω :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Solenoidal Ω (u t) ∧ eLpNorm (u t) 2 (dx Ω) ≤ M := by
    filter_upwards [hb,hg] with t ht ht'
    exact ⟨TraceNormal.solenoidal ho ht'.1 ht'.2,ht⟩
  obtain ⟨w,h₀,he,hw,hbound,hcont⟩ := TraceRep.representative ho hT
    (GraphApprox.velocity hK ha.1) hf ⟨M,hM,hs⟩
    (TraceScalar.slices ho hT (LiftMild.speed_start hd) hf hu hF hi)
  have hm : EnergyClass Ω w T := by
    have : SFinite (dx Ω) := by unfold dx; infer_instance
    refine ⟨hu.aestronglyMeasurable.congr ?_,hbound,G,hG,?_⟩
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
      exact congrFun (Eq.symm hp) _
    filter_upwards [he,hg] with t ht ht'
    rw [ht]
    exact ht'.1
  have H' : EnergyData.Valid ⟨a,d,T,f,w,F⟩ K :=
    ⟨ha,hd,hT,hf,hF,hm,EventuallyEq.of_eq h₀,hw,hcont,TraceEnergy.momentum hi he⟩
  obtain ⟨hl,hr⟩ := masses he Ω
  rw [← hl,← hr]
  exact h _ H'

end Finn
