-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteRates

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteCommon


open scoped ContDiff
open Finn.Finite EnergyTest
variable {Ω : Set Plane} {k : ℝ} {h : Speed} {φ ψ u b c e : Flow} {F G : Stress}

open FiniteRates

variable {t : ℝ}

def probes (Ω : Set Plane) : Set (X Ω) :=
  (fun v => coordinates Ω v (grad v)) '' {v | DualMild.Probe Ω v}

private theorem two_limit {v : Field} {f : ℕ → Field} (hv : MemLp v 2 (dx Ω))
    (hf : ∀ n, MemLp (f n) 2 (dx Ω))
    (h : Tendsto (fun n => eLpNorm (f n - v) 2 (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => AnnulusBuild.two Ω (f n)) atTop (𝓝 (AnnulusBuild.two Ω v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [fun n => AnnulusBuild.two_dist (hf n) hv]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

theorem limit {v : Field} {D : Force} (hg : EnergyVariational.GraphDensity Ω)
    (hz : ZeroTrace Ω v D) (hs : Solenoidal Ω v) :
    coordinates Ω v D ∈ closure (probes Ω) := by
  obtain ⟨q,hq,h₁,h₂⟩ := hg v D hz hs
  have hcol (i : Fin 2) :
      Tendsto (fun n => AnnulusBuild.two Ω (Dx i (q n))) atTop
        (𝓝 (AnnulusBuild.two Ω (fun y => D y i))) := by
    have hf (n : ℕ) := DualMild.smooth_mem (Tested.smooth_Dx (hq n).1 i)
    refine two_limit (hz.2.1.eval i) hf (tendsto_const_nhds.squeeze h₂ (fun _ => zero_le) ?_)
    intro n
    exact eLpNorm_mono ((hf n).sub (hz.2.1.eval i)).aestronglyMeasurable
      (fun y => norm_le_pi_norm ((grad (q n) - D) y) i)
  have hl := (two_limit hz.1 (fun n => DualMild.smooth_mem (hq n).1) h₁).prodMk_nhds
    ((hcol 0).prodMk_nhds (hcol 1))
  exact mem_closure_of_tendsto hl (Eventually.of_forall fun n => ⟨q n,hq n,rfl⟩)

private theorem restrict {b : Flow} (ht : t ≤ k)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k)) :
    MemLp (Function.uncurry b) 2 (cylinder Ω t) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact hb.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _
    (Ioo_subset_Ioo_right ht)) le_rfl)

private theorem closed (H : Slices Ω k u b c e G) (ht : t ≤ k) :
    IsClosed (agrees Ω u b c e t) := by
  refine isClosed_eq (continuous_const.inner (𝕜 := ℝ) continuous_fst) ?_
  exact (((continuous_work (restrict ht H.body)).comp continuous_fst).add
    ((continuous_work (restrict ht H.left)).comp continuous_snd.fst)).add
      ((continuous_work (restrict ht H.right)).comp continuous_snd.snd)

private theorem probe (H : Slices Ω k u b c e G) (x : X Ω) (hx : x ∈ probes Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 k), x ∈ agrees Ω u b c e t := by
  obtain ⟨v,hv,rfl⟩ := hx
  filter_upwards [ae_restrict_mem measurableSet_Ioo,H.trace,H.test _ hv] with t ht hu he
  exact (agrees_iff hu.1.1 (restrict ht.2.le H.body) (restrict ht.2.le H.left)
    (restrict ht.2.le H.right) (DualMild.smooth_mem hv.1)
    (D := grad v) (fun i => DualMild.smooth_mem (Tested.smooth_Dx hv.1 i))).mpr he

/-- Select a common set of full measure first. On it the equation
can be tested with any solenoidal velocity in the zero-trace graph. -/
theorem common (hg : EnergyVariational.GraphDensity Ω) (H : Slices Ω k u b c e G) :
    Common Ω k u b c e := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  obtain ⟨S,hS,hsub,hd⟩ := TopologicalSpace.exists_countable_dense_subset (probes Ω)
  have he : ∀ᵐ t ∂volume.restrict (Ioo 0 k), ∀ x ∈ S, x ∈ agrees Ω u b c e t :=
    (ae_ball_iff hS).mpr fun x hx => probe H x (hsub hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,H.trace,he] with t ht hu ht'
  intro v D hz hs
  have hset : closure (probes Ω) ⊆ agrees Ω u b c e t :=
    closure_minimal (hd.trans (closure_minimal (fun x hx => ht' x hx)
      (closed H ht.2.le))) (closed H ht.2.le)
  exact (agrees_iff hu.1.1 (restrict ht.2.le H.body) (restrict ht.2.le H.left)
    (restrict ht.2.le H.right) hz.1 (fun i => hz.2.1.eval i)).mp (hset (limit hg hz hs))

end Finn.FiniteCommon
