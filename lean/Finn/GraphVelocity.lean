-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.GraphFinish
public import Finn.DualMildDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.GraphApprox


open scoped ContDiff
open Finn.Geometry
variable {B C Ω : Set Plane} {v : Field} {D : Force} {x z : Plane}

/-- The velocity-only version does not presuppose a weak gradient.
It applies to the data in the definition of the starting problem. -/
def FitsTwo (v : Field) (C : Set Plane) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ u : Field, ContDiff ℝ ∞ u ∧
    (∀ y, divV u y = 0) ∧ Disjoint (tsupport u) C ∧ eLpNorm (u-v) 2 volume < ε

theorem shift_two (hv : MemLp v 2 volume) (p : Patch B)
    (h : ∀ t ∈ Ioc (0:ℝ) p.δ, FitsTwo v (p.keep C (t • p.d))) :
    FitsTwo v C := by
  let t := fun n => min (size n) p.δ
  have ht (n : ℕ) : t n ∈ Ioc (0:ℝ) p.δ := ⟨lt_min (size_pos n) p.pos,min_le_right _ _⟩
  let z := fun n => t n • p.d
  have hz : Tendsto z atTop (𝓝 0) := by
    have hl : Tendsto t atTop (𝓝 0) :=
      tendsto_const_nhds.squeeze size_lim (fun n => (ht n).1.le) fun _ => min_le_left _ _
    simpa only [zero_smul] using hl.smul_const p.d
  choose u hc hs hd h₁ using fun n =>
    h _ (ht n) _ (ENNReal.ofReal_pos.mpr (size_pos n))
  choose ψ hψ _ he using fun n => Cutoff.exists_stream (hc n) (hs n)
  have hshift := GraphShift.limits_two p.smooth hψ hv
    (tends (fun n => by rw [he]; exact h₁ n)) hz
  intro ε hε
  obtain ⟨n,hn⟩ := (hshift.eventually (gt_mem_nhds hε)).exists
  have he' := p.smooth_move (hψ n) (z n)
  exact ⟨_,smooth_streamVelocity he',divV_streamVelocity he',
    p.protect (hψ n) (by rw [he]; exact hd n),hn⟩

theorem velocity {K : Set Plane} (hK : Body K) {a : ℝ} (ha : 0 < a) :
    DualMild.Density (exterior K a) := by
  intro v hv
  let Ω := exterior K a
  have hk : IsCompact Ωᶜ := by
    rw [show Ω = exterior K a from rfl,exterior,compl_compl]
    exact hK.2.2.1.image (by fun_prop)
  have ho := hk.isClosed.isOpen_compl
  rw [compl_compl] at ho
  have hm := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hv.1
  have h : FitsTwo (Ω.indicator v) Ωᶜ := by
    refine cover hk ?_ _ ?_ ?_
    · intro x hx
      obtain ⟨U,d,δ,hU,hx',hδ,he⟩ := GraphInward.inward hK ha hx
      exact patch hU hx' hδ he
    · intro C hc hsub
      obtain ⟨u,hu,h₁⟩ := GraphMollify.approx_two ho hc hsub hv.1 hv.2
      intro ε hε
      obtain ⟨n,hn⟩ := (h₁.eventually (gt_mem_nhds hε)).exists
      exact ⟨_,(hu n).1,(hu n).2.1,(hu n).2.2.1,hn⟩
    intro C _ _ p h'
    exact shift_two hm p h'
  let δ := fun n => ENNReal.ofReal (size n)
  have hd (n) : 0 < δ n := ENNReal.ofReal_pos.mpr (size_pos n)
  choose w hc hs hz h₁ using fun n => h _ (hd n)
  have hw (n) : MemLp (w n) 2 volume := by
    have hh := (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr
      ((h₁ n).trans ENNReal.ofReal_lt_top)
    simpa only [sub_add_cancel] using hh.add hm
  choose f hf hvel using fun n => GraphInfinity.compact_two hk (hc n) (hs n) (hz n) (hw n)
  choose j hj using fun n => ((hvel n).eventually (gt_mem_nhds (hd n))).exists
  rw [compl_compl] at hf
  refine ⟨fun n => f n (j n),fun n => hf n _,?_⟩
  have hl := (tends hj).add (tends h₁)
  rw [zero_add] at hl
  refine tendsto_const_nhds.squeeze hl (fun _ => zero_le) fun n => ?_
  have he : v =ᵐ[dx Ω] Ω.indicator v := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    exact (indicator_of_mem hy _).symm
  rw [eLpNorm_congr_ae ((EventuallyEq.rfl (f := f n (j n))).sub he)]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  simpa only [sub_add_sub_cancel] using
    (eLpNorm_add_le (f := f n (j n) - w n) (g := w n - Ω.indicator v) (μ := volume)
      (by norm_num : (1:ℝ≥0∞) ≤ 2))

end Finn.GraphApprox
