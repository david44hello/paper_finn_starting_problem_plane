-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ContinuationUnique

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation.Local

variable {Ω : Set Plane} {s t b : ℝ} {x y v : Flow} {R : Flow → Flow}

/-- L⁴ space for the increment, independent of the fixed history. -/
abbrev Y (Ω : Set Plane) (s t : ℝ) := Lp Vec 4 (slab Ω s t)

def trial (x : Flow) (z : Y Ω s t) : Flow :=
  fun u y => if u ∈ Ioo s t then z (u,y) else x u y

theorem trial_loc (hx : Loc Ω x) (z : Y Ω s t) : Loc Ω (trial x z) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let A := Ioo s t ×ˢ (univ : Set Plane)
  have hA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have hm : MemLp (A.indicator ⇑z) 4 (volume.prod (dx Ω)) := by
    rw [memLp_indicator_iff_restrict hA.nullMeasurableSet]
    exact (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := dx Ω) (Ioo s t)) ▸
      (show MemLp (⇑z) 4 ((volume.restrict (Ioo s t)).prod (dx Ω)) from Lp.memLp z)
  have he : Function.uncurry (trial x z) =
      A.indicator ⇑z + Aᶜ.indicator (Function.uncurry x) := by
    ext p
    by_cases h : p.1 ∈ Ioo s t <;> simp [Function.uncurry,trial,A,h]
  intro b hb
  rw [he]
  exact (hm.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).add
    ((hx _ hb).indicator hA.compl.nullMeasurableSet)

theorem left (x : Flow) (z : Y Ω s t) : EqTo Ω s (trial x z) x := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  unfold EqTo slab
  rw [Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
  have h : p.1 ∉ Ioo s t := fun a => (not_lt_of_ge hp.1.2.le) a.1
  exact ite_eq_right h

theorem right (x : Flow) (z : Y Ω s t) :
    Function.uncurry (trial x z) =ᵐ[slab Ω s t] ⇑z := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hm : ∀ᵐ p ∂slab Ω s t, p.1 ∈ Ioo s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hm] with p hp
  exact ite_eq_left hp

theorem trial_size (x : Flow) (z : Y Ω s t) :
    size Ω s t (trial x z) = ‖z‖ := by
  rw [size,N,eLpNorm_congr_ae (right x z),Lp.norm_def]

theorem trial_dist (x : Flow) (z w : Y Ω s t) :
    size Ω s t (trial x z - trial x w) = dist z w := by
  rw [Lp.dist_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((right x z).sub (right x w)))

theorem join (hl : EqTo Ω s x y)
    (hr : Function.uncurry x =ᵐ[slab Ω s t] Function.uncurry y) : EqTo Ω t x y := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hn : ∀ᵐ p : ℝ × Plane ∂volume.prod (dx Ω), p.1 ≠ s :=
    Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ u : ℝ, u ≠ s from volume.ae_ne s)
  unfold EqTo slab at hl ⊢
  unfold slab at hr
  rw [Measure.restrict_prod_eq_prod_univ] at hl hr ⊢
  have hI (a b : ℝ) : MeasurableSet (Ioo a b ×ˢ (univ : Set Plane)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  apply (ae_restrict_iff' (hI 0 t)).mpr
  filter_upwards [hn,(ae_restrict_iff' (hI 0 s)).mp hl,
    (ae_restrict_iff' (hI s t)).mp hr] with p hp he he' hpt
  rcases lt_or_gt_of_ne hp with h|h
  · exact he ⟨⟨hpt.1.1,h⟩,mem_univ _⟩
  · exact he' ⟨⟨h,hpt.1.2⟩,mem_univ _⟩

end Finn.Continuation.Local
