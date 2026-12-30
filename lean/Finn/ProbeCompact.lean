-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ProbeMild
public import Finn.ProbeRellich
public import Finn.ProbeTest
public import Finn.ProbeDetection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

open Annulus

theorem region (hK : Body K) (hd : Compact.SequenceData K T E Q t)
    {ρ : ℝ} (hρ : 0 < ρ) : Region K Q (innerBand ρ) (middle ρ) := by
  obtain ⟨_,⟨hk,hs⟩,_⟩ := nested hρ
  refine ⟨open_band _ _,hk,subset_closure.trans hs,open_band _ _,?_,?_⟩
  · have ha := (tendsto_nhds_of_tendsto_nhdsWithin hd.shrink).eventually
      (gt_mem_nhds (show 0 < 3*ρ/4 by linarith))
    filter_upwards [ha] with n hn
    exact fun y hy => by
      by_contra h
      exact hy.1.not_ge ((obstacle_radius hK (hd.solution n).1.1 h).trans hn).le
  intro g v B M G hm hv
  exact ProbeRellich.pair_vanish (open_band _ _) hk hs G.finite hm
    (fun n => ⟨G.smooth n,G.bound n⟩) G.weak hv

theorem four (hK : Body K) (hd : Compact.SequenceData K T E Q t) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, eLpNorm (Compact.slice K Q t n) 4 volume ≤ C := by
  obtain ⟨M,hM⟩ := hd.bounded
  refine ⟨4 * ENNReal.ofReal M, by finiteness, fun n => ?_⟩
  rw [Compact.slice,eLpNorm_indicator_eq_eLpNorm_restrict
    (Tested.measurable_exterior hK _).nullMeasurableSet]
  exact (Smoothing.four_le_sizeX (Tested.velocity_memLp (hd.solution n)
    (hd.times n)).aestronglyMeasurable).trans (mul_le_mul_right
      ((le_biSup (fun s => sizeX (exterior K (Q n).a) ((Q n).v s)) (hd.times n)).trans (hM n)) _)

theorem eight (hK : Body K) (h8 : Compact.UniformEight K Q t) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, eLpNorm (Compact.slice K Q t n) 8 (dx (Compact.ann ρ)) ≤ C := by
  obtain ⟨M,hM⟩ := h8
  refine ⟨ENNReal.ofReal M,ENNReal.ofReal_lt_top,fun n => ?_⟩
  have hm := Tested.measurable_exterior hK (Q n).a
  rw [Compact.slice, dx, eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
    Measure.restrict_restrict hm]
  have hsub : exterior K (Q n).a ∩ Compact.ann ρ ⊆ near (exterior K (Q n).a) :=
    fun _ hy => ⟨hy.1,hy.2.1⟩
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hsub)).trans (hM n)

/-- Lemma 6 on a fixed ring. Test the final velocity against an arbitrary
weakly null smooth sequence, then approximate its restriction in L².
The only local regularity used is for the L² forward orbits at positive
delay. No interior heat or div-curl estimate is required. -/
theorem annular (A : Operators K T P) (hE : Lift E) (hv : VanishingBody K T)
    (hp : LiftMild.ProjectedRegular K T) (ht : EnergyTest.Testing K)
    (hs : MildWeak.SpatialLaws K T) (hd : Compact.SequenceData K T E Q t)
    (hw : Compact.WeakZero (Compact.slice K Q t)) (h8 : Compact.UniformEight K Q t) :
    Compact.AnnularCompact (Compact.slice K Q t) := by
  intro ρ hρ σ hσ
  obtain ⟨_,hF,h4⟩ := four A.body hd
  obtain ⟨_,hB,hb⟩ := eight A.body h8 ρ
  have R := region A.body hd hρ.1
  have h := ProbeTest.strong (ann_meas ρ) R.compact R.openV (nested hρ.1).2.2.2
    hw hF hB h4 hb (fun g D hD hg hz =>
      tested A hE hv hp ht hs hd R ⟨hD,fun n => (hg n).1,fun n => (hg n).2,hz⟩)
  exact ⟨id,0,strictMono_id,MemLp.zero,by simpa [Function.comp_def] using h.comp hσ.tendsto_atTop⟩

/-- The weak and strong parts use the same sequence of terminal slices. -/
theorem estimate (A : Operators K T P) (hE : Lift E) (hv : VanishingBody K T)
    (hp : LiftMild.ProjectedRegular K T) (ht : EnergyTest.Testing K)
    (hs : MildWeak.SpatialLaws K T) (hb : Weak.BoundedPairings K T E)
    (hid : Weak.TestedIdentity K T E) : CompactEstimate K T E := by
  intro Q hQ ha hX hZ t ht'
  have hd : Compact.SequenceData K T E Q t := ⟨hQ,ha,hX,hZ,ht'⟩
  have hw := ProbeDetection.detection A.body hE (Weak.history A.body hE Weak.embedding)
    Cutoff.pointRemoval Q t hd (Weak.testLimit A.body hb hid hv hd)
  have h8 := Smoothing.uniformEight A.body hE A.window A.helmholtz
    (Smoothing.projected_of_laws A.project) Q t hd
  exact Compact.localSix_tendsto h8 (annular A hE hv hp ht hs hd hw h8) hw

end Finn.Probe
