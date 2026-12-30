-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildWindow
public import Finn.MildWeakPropagation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

open EnergyTest MildWeak

/-! Reuse the single spatial evolution laws of the mild-to-weak
argument. With these laws the new homogeneous data concern only the
energy space, joint representatives and weak continuity. -/

variable {K : Set Plane} {T : Evolution} {Q : Window.Projection} {a : ℝ}
  {e : Field} {h : Speed} {U : ℝ → Flow} {D : ℝ → Stress}

/-- No equation and no time-integrated forcing law occur in this input. -/
def ProjectedEnergy (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Continuous h → MeasurableSpeed h → ∀ e,
    MemLp e 2 (dx (exterior K a)) →
    ∃ U D, Orbit (exterior K a) h e U D ∧
      ∀ r ≥ 0, ∀ t > r, U r t =ᵐ[dx (exterior K a)] T.projected a h t r e

theorem Orbit.kernel (hu : Orbit (exterior K a) h e U D)
    (he : MemLp e 2 (dx (exterior K a))) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hc : Continuous h) (hh : MeasurableSpeed h) (hl : MildWeak.Laws K T)
    (hp : ∀ r ≥ 0, ∀ t > r, U r t =ᵐ[dx (exterior K a)] T.projected a h t r e) :
    Kernel (exterior K a) h e U D := by
  refine ⟨hu,?_⟩
  intro r hr k _ φ hφ
  let Ω := exterior K a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hs := smooth_of_test hφ
  have hq := hs.adj hc
  have hg : MemLp (Function.uncurry (adj h φ)) 2 (cylinder Ω k) := by
    rw [EnergyTest.cylinder,dx,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (hq.cont.memLp_of_hasCompactSupport hq.compact).restrict _
  have hm : MemLp (row U r) 2 (cylinder Ω k) :=
    mem_mass hu.joint.of_uncurry_left ((hu.cylinder_mass he r k).trans_lt
      (ENNReal.mul_lt_top (mass_fin he) ENNReal.ofReal_lt_top))
  have hi : Integrable (fun p => inner ℝ (row U r p) (Function.uncurry (adj h φ) p))
      (cylinder Ω k) := (hm.norm.integrable_mul hg.norm).mono'
        (hm.aestronglyMeasurable.inner hg.aestronglyMeasurable)
        (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  let q := fun t => pairing Ω (U r t) (adj h φ t)
  have heq : (∫ t in Ioo r k, q t) = ∫ t in Ioo 0 k, q t := by
    have hset : Ioi r ∩ Ioo 0 k = Ioo r k := by
      ext x
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hr.trans_lt h.1,h.2⟩⟩
    rw [← hset,← Measure.restrict_restrict measurableSet_Ioi]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [q,hu.causal r t (le_of_not_gt ht),pairing]
  refine (integral_prod _ hi).trans (heq.symm.trans ?_)
  rcases lt_or_ge r k with hk|hk
  · have ht : Test Ω (Iio k) φ := ⟨hφ.1,hφ.2.1,
      fun _ h => ⟨(hφ.2.2.1 h).1.2,(hφ.2.2.1 h).2⟩,hφ.2.2.2⟩
    refine Eq.trans ?_ (hl.projected a ha h hc hh r k hk φ ht e he).2.2
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
      pairing_eq_of_ae (hp r hr t ht.1) _
  · have hz : r ∉ Ioo 0 k := fun h => hk.not_gt h.2
    simp [Ioo_eq_empty_of_le hk,hs.probe.zero hz,pairing]

theorem ProjectedEnergy.projected (hp : ProjectedEnergy K T) (hl : MildWeak.Laws K T) :
    Projected K T := by
  intro a ha h hc hh e he
  obtain ⟨U,D,hu,hT⟩ := hp a ha h hc hh e he
  exact ⟨U,D,hu.kernel he ha hc hh hl hT,hT⟩

theorem ProjectedEnergy.of_spatial (hp : ProjectedEnergy K T)
    (hl : MildWeak.SpatialLaws K T) (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Smoothing.Projected K T Q) (hc : Window.Composition K T) :
    Projected K T :=
  hp.projected (hl.laws hw hq hid hc)

end Finn.LiftMild
