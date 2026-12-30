-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildClock
public import Finn.DualMildSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! A backward homogeneous solution on the lag interval is an ordinary
forward solution with stress −2∇v. The resulting duality statement is
independent of an evolution family or a Helmholtz projection. -/

variable {K Ω : Set Plane} {a s t : ℝ} {z b v φ : Flow} {F G H : Stress} {h : Speed}

private theorem reflected_density (v : Flow) (H : Stress) (h : Speed) (φ : Flow) (s t : ℝ) :
    let k := t-s
    let V := fun u => v (k-u)
    let D := fun u => H (k-u)
    density (fun u => h (u+s)) V 0 (-(D+D)) φ =
      (term V D φ 0 + term V D φ 1) + (term V D φ 0 + term V D φ 1) -
        fun p => density (reversed h t) v 0 0 (fun u => φ (k-u)) (k-p.1,p.2) := by
  intro k V D
  funext p
  have hd : deriv (fun u => φ (k-u) p.2) (k-p.1) = -deriv (fun u => φ u p.2) p.1 := by
    rw [deriv_comp_const_sub (f := fun u => φ u p.2), sub_sub_cancel]
  have he : t-(k-p.1) = p.1+s := by unfold k; ring
  simp only [density, term, MildWeak.space, V, D, reversed, hd, he, sub_sub_cancel,
    Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, inner_zero_left, lap, grad, pair,
    Fin.sum_univ_two, neg_smul, inner_add_right, inner_add_left, inner_neg_right,
    inner_neg_left]
  ring

theorem reflect_forced (hv : Admissible Ω (t-s) v H)
    (he : Momentum Ω (Ioo 0 (t-s)) (reversed h t) v 0) :
    let D := fun u => H (t-s-u)
    Forced Ω (t-s) (fun u => h (u+s)) (fun u => v (t-s-u)) 0 (-(D+D)) := by
  intro D φ hφ
  let k := t-s
  have ht : Test Ω (Ioo 0 k) (fun u => φ (k-u)) := by
    refine retime_test (Homeomorph.subLeft k) (contDiff_const.sub contDiff_id) ?_ hφ
    intro u hu
    change k-u ∈ Ioo 0 k at hu
    exact ⟨by linarith [hu.2], sub_pos.mp hu.1⟩
  obtain ⟨hi,h0⟩ := forced_of_momentum he _ ht
  obtain ⟨hi',h0'⟩ := retime_zero (Homeomorph.subLeft k)
    (volume.measurePreserving_sub_left k) hi h0
  obtain ⟨i0,e0⟩ := term_zero (reflect_admissible hv) hφ 0
  obtain ⟨i1,e1⟩ := term_zero (reflect_admissible hv) hφ 1
  dsimp only [D]
  rw [reflected_density v H h φ s t]
  have isum := i0.add i1
  refine ⟨(isum.add isum).sub hi', ?_⟩
  change (∫ p, ((term _ _ φ 0 + term _ _ φ 1) + (term _ _ φ 0 + term _ _ φ 1) -
    fun p : ℝ × Plane => density (reversed h t) v 0 0 (fun u => φ (k-u))
      (Homeomorph.subLeft k p.1,p.2)) p ∂volume.prod (dx Ω)) = 0
  rw [integral_sub' (isum.add isum) hi', integral_add' isum isum,
    integral_add' i0 i1, e0, e1, h0', add_zero, add_zero, sub_zero]

def source (Ω : Set Plane) (b v : Flow) (F H : Stress) (t u : ℝ) : ℝ :=
  pairing Ω (b u) (v (t-u)) - ∫ y, pair (F u y) (H (t-u) y) ∂dx Ω

theorem translate_integral {f g : ℝ → ℝ} (hi : IntegrableOn g (Ioo 0 (t-s)))
    (he : ∀ᵐ u ∂volume.restrict (Ioo 0 (t-s)), g u = f (u+s)) :
    IntegrableOn f (Ioo s t) ∧ (∫ u in Ioo 0 (t-s), g u) = ∫ u in Ioo s t, f u := by
  have hp := translate_measure s t
  have hm := measurableEmbedding_addRight s
  exact ⟨(hp.integrable_comp_emb hm).mp (hi.congr he),
    (integral_congr_ae he).trans (hp.integral_comp hm f)⟩

/-- The scalar integration by parts formula, including both traces.
No differentiability in time or strong continuity is assumed of either
field. The original equation is used only on (s,t). -/
theorem duality (ht : Testing K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hh : MeasurableSpeed h) (hs : 0 ≤ s) (hst : s < t)
    (hz : Admissible (exterior K a) t z G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder (exterior K a) t))
    (hf : MemLp (Function.uncurry F) 2 (cylinder (exterior K a) t))
    (ez : OnInterval (exterior K a) s t h z b F)
    (hv : Admissible (exterior K a) (t-s) v H)
    (ev : Momentum (exterior K a) (Ioo 0 (t-s)) (reversed h t) v 0) :
    let Ω := exterior K a
    IntegrableOn (source Ω b v F H t) (Ioo s t) ∧
    pairing Ω (z t) (v 0) = pairing Ω (z s) (v (t-s)) +
      ∫ u in Ioo s t, source Ω b v F H t u := by
  intro Ω
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hspeed : MeasurableSpeed (fun u => h (u+s)) :=
    ⟨hh.1.comp (measurable_id.add measurable_const), fun u => hh.2 _⟩
  have hbt := translate_mem hs hb
  have hft := translate_mem hs hf
  have hvt := reflect_admissible hv
  obtain ⟨hi,he⟩ := endpoint ht ha (sub_pos.mpr hst) hspeed (translate_admissible hs hz)
    hbt hft (translate_forced ez) hvt (reflect_forced hv ev)
  let W := work (fun u => b (u+s)) (fun u => v (t-s-u))
    (fun u => F (u+s)) (fun u => H (t-s-u))
  have iw : Integrable W (cylinder Ω (t-s)) := hi
  have hsour : ∀ᵐ u ∂volume.restrict (Ioo 0 (t-s)),
      (∫ y, W (u,y) ∂dx Ω) = source Ω b v F H t (u+s) := by
    filter_upwards [slices hbt, slices hft, hvt.trace] with u hu hf' hv'
    simp only [W, work, source, pairing, show t-(u+s) = t-s-u by ring]
    exact integral_sub (inner_integrable hu hv'.1) (pair_integrable hf' hv'.2.1)
  obtain ⟨hi',he'⟩ := translate_integral (f := source Ω b v F H t)
    iw.integral_prod_left hsour
  refine ⟨hi', ?_⟩
  rw [← he', ← integral_prod _ iw]
  simpa only [sub_add_cancel, sub_self, zero_add, sub_zero] using he

end Finn.DualMild
