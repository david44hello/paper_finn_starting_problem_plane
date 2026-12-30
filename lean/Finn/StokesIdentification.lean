-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteSolver
public import Finn.ContinuationResponse
public import Finn.VolterraJointRegular
public import Finn.WindowInputs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesIdentification

open EnergyTest VolterraJoint

/-! Identification in the energy space. The projection appearing in the
operator assumptions is initially only a bounded map into solenoidal
fields. Its pairings, including the sharp contraction, follow here
from the two orbits as the lag decreases to zero. -/

variable {K : Set Plane} {T : Evolution} {P : Window.Projection}
  {a : ℝ} {f g : Field} {h : Speed}

theorem orbit (A : Operators K T P) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hc : Continuous h) (hh : MeasurableSpeed h)
    (hf : Datum (exterior K a) f) :
    let Ω := exterior K a
    ∃ v : Flow, v 0 =ᵐ[dx Ω] f ∧
      (∀ r > 0, v r =ᵐ[dx Ω] T.forward a h r 0 f) ∧
      (∀ k > 0, ∃ G, Admissible Ω k v G) ∧ Momentum Ω (Ioi 0) h v 0 := by
  have hd := GraphApprox.velocity A.body ha.1
  have hz := ReverseFlow.zeroSolver (FiniteSolver.solver A.body)
  obtain ⟨V,D,_,_,ho⟩ := A.orbits ha hh hf
  refine ⟨V 0,(ho 0).initial,fun r hr => ?_,fun k hk =>
    ⟨D 0,(energy A (testing A.body) hz hm ha hd hh hf (ho 0) hk).1⟩,
    Continuation.orbit_momentum A (testing A.body) hz hm ha hd hc hh hf (ho 0)⟩
  simpa using (ho 0).velocity r hr

theorem at_zero (A : Operators K T P) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hf : Datum (exterior K a) f)
    (hg : MemLp g 2 (dx (exterior K a))) :
    Tendsto (fun r => pairing (exterior K a) (T.forward a 0 r 0 f) g)
      (𝓝[>] (0:ℝ)) (𝓝 (pairing (exterior K a) f g)) := by
  obtain ⟨v,hi,he,hv,_⟩ := orbit A hm ha continuous_const AnnulusBuild.zero_speed hf
  obtain ⟨_,had⟩ := hv 1 one_pos
  have hlim := had.weak g hg 0 (left_mem_Icc.mpr zero_le_one)
  rw [← DualMild.pairing_congr hi (EventuallyEq.rfl (f := g))]
  refine (hlim.tendsto.mono_left (nhdsWithin_le_of_mem ?_)).congr' ?_
  · exact inter_mem (mem_of_superset self_mem_nhdsWithin Ioi_subset_Ici_self)
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact DualMild.pairing_congr (he r hr) EventuallyEq.rfl

theorem orthogonal (A : Operators K T P) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hf : MemLp f 2 (dx (exterior K a))) :
    let Ω := exterior K a
    Datum Ω (P a f) ∧ eLpNorm (P a f) 2 (dx Ω) ≤ eLpNorm f 2 (dx Ω) ∧
      ∀ g, Datum Ω g → pairing Ω (P a f) g = pairing Ω f g := by
  let Ω := exterior K a
  have hd := GraphApprox.velocity A.body ha.1
  obtain ⟨_,_,hp⟩ := A.helmholtz 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hp
  obtain ⟨h₁,h₂,_⟩ := hp a ha f hf
  have hpf : Datum Ω (P a f) := ⟨h₁,h₂⟩
  obtain ⟨w,hw,hb,he⟩ := projection hd hf
  have hsame : P a f =ᵐ[dx Ω] w := by
    apply DualMild.eq_of_probes hd hpf hw
    intro q hq
    have hq' := DualMild.smooth_mem hq.1
    refine tendsto_nhds_unique (at_zero A hm ha hpf hq')
      ((at_zero A hm ha hw hq').congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h₃ := projected_eq A ha hd AnnulusBuild.zero_speed (show 0 < r from hr) hf hw he
    have h₄ := (A.project a ha 0 AnnulusBuild.zero_speed 0 r hr).2 f hf
    exact DualMild.pairing_congr (h₃.trans h₄) EventuallyEq.rfl
  refine ⟨hpf,(eLpNorm_congr_ae hsame).trans_le hb,fun g hg => ?_⟩
  exact (DualMild.pairing_congr hsame EventuallyEq.rfl).trans (he g hg)

end Finn.StokesIdentification
