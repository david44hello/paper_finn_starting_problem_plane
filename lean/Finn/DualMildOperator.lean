-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildReverse
public import Finn.TestedDual
public import Finn.RestartNormLinear

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! At a positive lag the adjoint is tested only on smooth compact
solenoidal data. A gradient of the representative selected by the
operator must agree with the weak gradient in its energy class. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection} {a s t : ℝ}
  {z b : Flow} {F G : Stress} {h : Speed} {f g : Field}

def Probe (Ω : Set Plane) (g : Field) : Prop :=
  SmoothTest Ω g ∧ ∀ y, divV g y = 0

def Gradient (K : Set Plane) (T : Evolution) (P : Window.Projection) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    ∀ g : Field, Probe (exterior K a) g → ∀ H : Force,
      ZeroTrace (exterior K a) (T.adjoint a h t s g) H →
      grad (T.adjoint a h t s (P a g)) =ᵐ[dx (exterior K a)] H

def response (T : Evolution) (a : ℝ) (h : Speed) (t : ℝ) (b : Flow) (F : Stress) : Flow :=
  fun u => T.divergence a h t u (F u) + T.projected a h t u (b u)

def integralTest (Ω : Set Plane) (Y : Flow) (g : Field) (u : ℝ) := pairing Ω (Y u) g

def orbit (T : Evolution) (a : ℝ) (h : Speed) (t : ℝ) (g : Field) : Flow :=
  fun u => T.adjoint a h t (t-u) g

/-- Only the homogeneous equation on this one lag interval is used.
In particular, the zero-drift argument needs no nonzero-drift equation. -/
def OrbitEquation (K : Set Plane) (T : Evolution) (a : ℝ) (h : Speed) (t k : ℝ) : Prop :=
  ∀ g, Probe (exterior K a) g →
    (∃ H, Admissible (exterior K a) k (orbit T a h t g) H) ∧
    Momentum (exterior K a) (Ioo 0 k) (reversed h t) (orbit T a h t g) 0

theorem pairing_congr {f' g' : Field} (hf : f =ᵐ[dx Ω] f') (hg : g =ᵐ[dx Ω] g') :
    pairing Ω f g = pairing Ω f' g' := by
  apply integral_congr_ae
  filter_upwards [hf, hg] with y hy hy'
  rw [hy, hy']

private theorem dual_two (hd : Window.Duality K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hg : MemLp g 2 (dx (exterior K a))) :
    let Ω := exterior K a
    (∀ f, Datum Ω f → MemLp (T.forward a h t s f) 2 (dx Ω) →
      pairing Ω (T.forward a h t s f) g = pairing Ω f (T.adjoint a h t s (P a g))) ∧
    (∀ D, MemLp D 2 (dx Ω) → MemLp (T.divergence a h t s D) 2 (dx Ω) →
      pairing Ω (T.divergence a h t s D) g =
        -(∫ y, pair (D y) (grad (T.adjoint a h t s (P a g)) y) ∂dx Ω)) := by
  intro Ω
  have hm : MemLp g (ENNReal.ofReal (Real.conjExponent 2)) (dx Ω) := by
    norm_num [Real.conjExponent]
    exact hg
  obtain ⟨hv, hf⟩ := hd a ha h hh s t hst 2 le_rfl 2 le_rfl g hm
  constructor
  · intro f hdf hmf
    have he := hv false f (by simpa [Window.velocity, Datum] using hdf)
      (inner_integrable hmf hg)
    simpa only [Window.flow, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      neg_neg] using he
  · intro D hD hmD
    exact hf D (by simpa using hD) (inner_integrable hmD hg)

theorem initial_pair (hw : Window K T) (hd : Window.Duality K T P)
    (hp : Tested.ProjectionLaws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hg : Probe (exterior K a) g)
    (hf : Datum (exterior K a) f) :
    pairing (exterior K a) (T.forward a h t s f) g =
      pairing (exterior K a) f (orbit T a h t g (t-s)) := by
  have hm := (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh hst hf.1 hf.2).1
  rw [(dual_two hd ha hh hst (smooth_mem hg.1)).1 f hf hm, orbit, sub_sub_cancel]
  exact pairing_congr Filter.EventuallyEq.rfl ((hp a ha h hh s t hst).1 g hg.1 hg.2)

private theorem response_pair (hw : Window K T) (hq : Window.Helmholtz K P)
    (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (hgrad : Gradient K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hg : Probe (exterior K a) g)
    (hb : MemLp (b s) 2 (dx (exterior K a))) (hf : MemLp (F s) 2 (dx (exterior K a)))
    {H : Stress} (hv : ZeroTrace (exterior K a) (orbit T a h t g (t-s)) (H (t-s))) :
    integralTest (exterior K a) (response T a h t b F) g s =
      source (exterior K a) b (orbit T a h t g) F H t s := by
  have hm := smooth_mem hg.1
  obtain ⟨hm₁,he₁⟩ := (Tested.duality_of_window hw hq hd hp).projected
    a ha h hh s t hst g hg.1 hg.2 _ hb
  have hm₂ := Tested.divergence_mem hw ha hh hst hf
  have he₂ := (dual_two hd ha hh hst hm).2 (F s) hf hm₂
  rw [orbit, sub_sub_cancel] at hv
  have hG := hgrad a ha h hh s t hst g hg _ hv
  rw [integralTest, response, Tested.pairing_add (inner_integrable hm₂ hm)
    (inner_integrable hm₁ hm), he₂, he₁, source, orbit, sub_sub_cancel, add_comm, sub_eq_add_neg]
  congr 2
  apply integral_congr_ae
  filter_upwards [hG] with y hy
  rw [hy]

theorem response_eq (hw : Window K T) (hq : Window.Helmholtz K P)
    (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (hgrad : Gradient K T P) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hs : 0 ≤ s) (hg : Probe (exterior K a) g)
    (hb : MemLp (Function.uncurry b) 2 (cylinder (exterior K a) t))
    (hf : MemLp (Function.uncurry F) 2 (cylinder (exterior K a) t))
    {H : Stress} (hv : Admissible (exterior K a) (t-s) (orbit T a h t g) H) :
    integralTest (exterior K a) (response T a h t b F) g =ᵐ[volume.restrict (Ioo s t)]
      source (exterior K a) b (orbit T a h t g) F H t := by
  have hmeas := lag_measure s t
  have hl := Measure.restrict_mono_set (volume : Measure ℝ) (Ioo_subset_Ioo_left (b := t) hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hl (slices hb),
    ae_mono hl (slices hf), hmeas.quasiMeasurePreserving.ae hv.trace] with u hu hu₁ hu₂ hu₃
  exact response_pair hw hq hd hp hgrad ha hh hu.2 hg hu₁ hu₂ hu₃

theorem terminal_eq (hi : Adjoint.Diagonal K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hg : Probe (exterior K a) g) (t : ℝ) :
    orbit T a h t g 0 =ᵐ[dx (exterior K a)] g := by
  rw [orbit, sub_zero]
  exact hi a ha h hh t g hg.1 hg.2

/-- Tested variation of constants for a smooth compact solenoidal test.
The field and both sources have exactly the hypotheses of LinearMild. -/
theorem compact_test (ht : Testing K) (hw : Window K T) (hq : Window.Helmholtz K P)
    (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (hi : Adjoint.Diagonal K T) (hv : OrbitEquation K T a h t (t-s)) (hgrad : Gradient K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hs : 0 ≤ s) (hst : s < t)
    (hz : Admissible (exterior K a) t z G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder (exterior K a) t))
    (hf : MemLp (Function.uncurry F) 2 (cylinder (exterior K a) t))
    (ez : OnInterval (exterior K a) s t h z b F)
    (hg : Probe (exterior K a) g) :
    let Ω := exterior K a
    let w := integralTest Ω (response T a h t b F) g
    IntegrableOn w (Ioo s t) ∧ pairing Ω (z t) g =
      pairing Ω (T.forward a h t s (z s)) g + ∫ u in Ioo s t, w u := by
  intro Ω w
  obtain ⟨⟨H,hH⟩,ev⟩ := hv g hg
  obtain ⟨hj,he⟩ := duality ht ha hh hs hst hz hb hf ez hH ev
  have heq := response_eq hw hq hd hp hgrad ha hh hs hg hb hf (H := H) hH
  refine ⟨hj.congr heq.symm, ?_⟩
  have h0 : s ∈ Icc 0 t := ⟨hs,hst.le⟩
  rw [initial_pair hw hd hp ha hh hst hg ⟨hz.mem h0, hz.sol s h0⟩, integral_congr_ae heq]
  exact (pairing_congr (f := z t) Filter.EventuallyEq.rfl (terminal_eq hi ha hh hg t).symm).trans he

end Finn.DualMild
