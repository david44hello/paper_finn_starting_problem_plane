-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Chain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Nonvacuity

/-! A nonzero projection and a nonvanishing short orbit follow from the
joint operator assumptions. This is conditional on their realization.
It tests the meaning of an assumed family, not its existence. -/

variable {K : Set Plane} {D : FixedDomain.Data} {a : ℝ}

theorem fixes (H : ClassicalData.Equations K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    {f : Field} (hf : Datum (exterior K a) f) :
    D.projection a f =ᵐ[dx (exterior K a)] f := by
  obtain ⟨hp,_,he⟩ := H.helmholtz a ha f hf.1
  exact DualMild.eq_of_probes (GraphApprox.velocity H.body ha.1) hp hf fun q hq =>
    he _ (Geometry.datum_of_smoothTest hq.1 hq.2)

theorem nonzero (H : ClassicalData.Equations K D) (ha : a ∈ Ioc (0:ℝ) (1/4)) :
    let Ω := exterior K a
    ∃ g, SmoothTest Ω g ∧ (∀ y, divV g y = 0) ∧ Datum Ω g ∧
      0 < eLpNorm (D.projection a g) 2 (dx Ω) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < pairing Ω (D.stokesAt a t g) g := by
  intro Ω
  obtain ⟨g,hg,hdiv,hd,hpos,hfin⟩ := Geometry.exists_nonzero_exterior_datum H.body a
  have hgg : 0 < pairing Ω g g := by
    rw [← AnnulusBuild.two_inner hd.1 hd.1,real_inner_self_eq_norm_sq,
      AnnulusBuild.two,dite_eq_left hd.1,Lp.norm_toLp]
    exact sq_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne)
  refine ⟨g,hg,hdiv,hd,?_,?_⟩
  · rwa [eLpNorm_congr_ae (fixes H ha hd)]
  have ht := StokesIdentification.at_zero H.operators H.mild ha hd hd.1
  filter_upwards [ht.eventually (lt_mem_nhds hgg)] with t hp
  rw [FixedDomain.Data.evolution, VolterraSelect.zero_run] at hp
  simpa only [FixedDomain.Data.raw,sub_zero] using hp

end Finn.Nonvacuity
