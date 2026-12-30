-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraRestartStressCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraRestart

open Window VolterraSpace VolterraBridge

/-! The auxiliary family in the high-exponent construction uses the
zero-speed forward map in both directions. Its duality and composition
can be supplied without any independent stress propagation hypothesis. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q p s t : ℝ} {f g : Field}

private theorem zero_speed : MeasurableSpeed 0 :=
  ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩

/-- At zero drift both signed clocks give the same series. -/
theorem zero_agree (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hst : s < t) (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hg : Good (exterior K a) p g) :
    Agree (exterior K a) (T.adjoint a 0 t s g) (T.forward a 0 t s g) := by
  let := exponent_fact hp₁
  let D := L.inputs hs hp ha hp₁ hp₂
  intro j i
  have ht := sub_pos.mpr hst
  have h₁ := component_eq hK hi hr D zero_speed true (-t) ht hg j i
  have h₂ := component_eq hK hi hr D zero_speed false s ht hg j i
  simp only [flow, signedSpeed, Bool.false_eq_true, ↓reduceIte, neg_neg, Pi.zero_apply,
    neg_zero, add_sub_cancel, show -(-t+(t-s)) = s by ring] at h₁ h₂
  exact h₁.trans h₂.symm

theorem frozen_duality (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (hd : Duality K T P) : Duality K (VolterraTop.frozen T) P := by
  intro a ha h hh s t hst q hq r hqr g Ω hg
  have hr₁ := (Real.HolderConjugate.conjExponent (one_lt_two.trans_le (hq.trans hqr))).symm.lt
  have hr₂ := conj_le_two (hq.trans hqr)
  obtain ⟨_,_,hP⟩ := hp _ hr₁
  obtain ⟨hm,hsol,_⟩ := hP a ha g hg
  have hpg : Good Ω (Real.conjExponent r) (P a g) := ⟨hm,hsol⟩
  have hcomp {u v : ℝ} (huv : u < v) :=
    zero_agree hK hs hp L hi hr ha huv hr₁ hr₂ hpg
  have hpair {u v : ℝ} (huv : u < v) (f : Field) (hf : Good Ω q f)
      (hint : Integrable (fun y => inner ℝ (T.forward a 0 v u f y) (g y)) (dx Ω)) :
      pairing Ω (T.forward a 0 v u f) g = pairing Ω f (T.forward a 0 v u (P a g)) := by
    have he := (hd a ha 0 zero_speed u v huv q hq r hqr g hg).1 false f hf hint
    simp only [flow, Bool.false_eq_true, Bool.not_false, ↓reduceIte, neg_neg] at he
    refine he.trans (integral_congr_ae ?_)
    filter_upwards [hcomp huv false 0] with y hy
    exact congrArg (inner ℝ (f y)) hy
  constructor
  · intro b f hf hint
    cases b
    · simpa only [flow, VolterraTop.frozen, Bool.false_eq_true, Bool.not_false,
        ↓reduceIte, neg_neg] using hpair hst f hf hint
    · exact hpair (neg_lt_neg hst) f hf hint
  · intro F hF hint
    refine ((hd a ha 0 zero_speed s t hst q hq r hqr g hg).2 F hF hint).trans ?_
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (hcomp hst true)] with y hy
    exact congrArg (pair (F y)) (funext hy)

/-- The high-side zero-speed laws require only a velocity semigroup
in addition to the low construction, the full duality and stress outputs. -/
theorem frozen_laws (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T)
    (hv : Velocities K (VolterraTop.frozen T)) : VolterraTop.Laws K T P :=
  ⟨hs,hp,frozen_composition hK hs hp L hi hr H hd ho hv,frozen_duality hK hs hp L hi hr hd⟩

section Measurability

variable [Fact (1 ≤ ENNReal.ofReal q)]

/-- A separating family of Lᵖ tests detects strong measurability in
the separable quotient. Only a countable subfamily is needed. -/
private theorem strong_of_observations (hq : 1 < q) {v : ℝ → X Ω q}
    (hm : ∀ (g : Field) (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx Ω)),
      StronglyMeasurable (fun r => VolterraTop.observe hq hg (v r))) :
    StronglyMeasurable v := by
  let : Fact (ENNReal.ofReal q ≠ ⊤) := ⟨ENNReal.ofReal_ne_top⟩
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have : SecondCountableTopology (X Ω q) := by unfold X dx; infer_instance
  let ι := {g : Field // MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx Ω)}
  let obs (g : ι) := VolterraTop.observe hq g.property
  let U (i : ι) := {p : X Ω q × X Ω q | obs i p.1 ≠ obs i p.2}
  have ho (i) : IsOpen (U i) :=
    isOpen_ne_fun ((obs i).continuous.comp continuous_fst) ((obs i).continuous.comp continuous_snd)
  obtain ⟨I,hI,hU⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  let : Countable I := hI.to_subtype
  let A : X Ω q → I → ℝ := fun x i => obs i x
  have hc : Continuous A := continuous_pi fun i => (obs i).continuous
  have hi : Function.Injective A := by
    intro x y he
    refine VolterraTop.ext_of_observe hq fun g hg => ?_
    by_contra hn
    have hxy : (x,y) ∈ ⋃ i, U i := mem_iUnion.mpr ⟨⟨g,hg⟩,hn⟩
    rw [← hU] at hxy
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hxy
    exact hp (congrFun he ⟨i,hi⟩)
  let : MeasurableSpace (X Ω q) := borel _
  let : BorelSpace (X Ω q) := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  rw [← (hc.measurableEmbedding hi).measurable_comp_iff]
  exact measurable_pi_iff.mpr fun i => (hm _ i.val.property).measurable

private theorem low_observation (L : LowStokes K T P) (S : VolterraTop.Laws K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hq : 2 < q) (j : Bool)
    (hf : MemLp f (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    ∃ b : ℝ → ℝ, StronglyMeasurable b ∧
      (∀ t > 0, b t = pairing (exterior K a) f (component j 0 (T.forward a 0 t 0 (P a g)))) ∧
      ∀ t ≤ 0, b t = 0 := by
  let Ω := exterior K a
  let p := Real.conjExponent q
  have hqp := Real.HolderConjugate.conjExponent (one_lt_two.trans hq)
  let := hqp.ennrealOfReal
  let := exponent_fact hqp.symm.lt
  obtain ⟨_,_,hP⟩ := S.helmholtz _ hqp.symm.lt
  obtain ⟨hm,hsol,_⟩ := hP a ha g hg
  have hp : Good Ω p (P a g) := ⟨hm,hsol⟩
  let B := (innerSL ℝ (E := Vec)).lpPairing (dx Ω) (ENNReal.ofReal q)
    (ENNReal.ofReal p) (hf.toLp f)
  refine ⟨fun t => B (free K T a p j 0 (P a g) t),
    B.continuous.comp_stronglyMeasurable (L.orbit a ha p hqp.symm.lt (conj_le_two hq.le)
      j 0 _ hp), ?_, ?_⟩
  · intro t ht
    dsimp only [B]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,
      free_ae S.stokes hqp.symm.lt (conj_le_two hq.le) ha hp ht j 0] with y hy hy'
    rw [hy,hy']
    rfl
  · intro t ht
    dsimp only
    rw [free, ite_eq_right (not_lt.mpr ht), map_zero]

/-- The high Stokes orbit is measurable by low projected velocity tests.
This includes the prescribed value at all nonpositive lags. -/
theorem high_orbit (L : LowStokes K T P) (S : VolterraTop.Laws K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hq : 2 < q) (hf : Good (exterior K a) q f) :
    StronglyMeasurable (VolterraTop.free K T a q f) := by
  have hq₁ := one_lt_two.trans hq
  let := (Real.HolderConjugate.conjExponent hq₁).ennrealOfReal
  refine strong_of_observations hq₁ fun g hg => ?_
  obtain ⟨b,hb,hpos,hneg⟩ := low_observation L S ha hq false hf.1 hg
  convert hb using 1
  funext t
  by_cases ht : 0 < t
  · have he := S.free_ae hq ha hf ht
    have hm := (Lp.memLp _).ae_eq he
    have hint := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hm hg)
    rw [VolterraTop.observe_ae hq₁ hg he, hpos _ ht]
    simpa only [flow, component, VolterraTop.frozen, Bool.false_eq_true, Bool.not_false,
      ↓reduceIte, neg_neg] using
      (S.duality a ha 0 zero_speed 0 t ht q hq.le q le_rfl g hg).1 false f hf hint
  · rw [VolterraTop.free, ite_eq_right ht, map_zero, hneg t (not_lt.mp ht)]

/-- The very same observations of the first derivative give strong
measurability for a column of the stress operator at zero speed. -/
theorem high_column (L : LowStokes K T P) (S : VolterraTop.Laws K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hq : 2 < q) (x : X (exterior K a) q) :
    StronglyMeasurable (fun r => VolterraTop.columnOp K T a q r 0 x) := by
  have hq₁ := one_lt_two.trans hq
  let := (Real.HolderConjugate.conjExponent hq₁).ennrealOfReal
  refine strong_of_observations hq₁ fun g hg => ?_
  have hx := Lp.memLp x
  obtain ⟨b,hb,hpos,hneg⟩ := low_observation L S ha hq true hx hg
  convert hb.neg using 1
  funext t
  rw [Pi.neg_apply, VolterraTop.columnOp]
  by_cases ht : 0 < t
  · have hm := S.column_mem hq ha ht hx
    have hint := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hm hg)
    rw [ite_eq_left ht, VolterraTop.observe_ae hq₁ hg (VolterraTop.pack_ae hm), hpos _ ht]
    simpa [VolterraTop.frozen, component, pair, column, grad, Fin.sum_univ_two, pairing] using
      (S.duality a ha 0 zero_speed 0 t ht q hq.le q le_rfl g hg).2 _
        (column_size _ _ _ hx).1 hint
  · rw [ite_eq_right ht, map_zero, hneg t (not_lt.mp ht), neg_zero]

end Measurability

/-- Complete the high Stokes inputs. The only auxiliary composition
datum used here concerns velocities. Strong operator measurability
comes from low-exponent orbit observations and the autonomous lag law. -/
theorem highStokes (L : LowStokes K T P) (S : VolterraTop.Laws K T P) :
    VolterraTop.HighStokes K T P where
  composition := S.composition
  duality := S.duality
  orbit := by
    intro a ha q hq _ f hf
    exact high_orbit L S ha hq hf
  columns := by
    intro a ha q hq _ x
    exact (autonomous L S).stronglyMeasurable ha hq x (high_column L S ha hq x)

/-- Alternative to the bundled HighStokes hypothesis. In particular
no stress composition is assumed even for the frozen family. -/
theorem highStokes_of_frozen_velocity (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hl : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T)
    (hv : Velocities K (VolterraTop.frozen T)) : VolterraTop.HighStokes K T P :=
  highStokes L (frozen_laws hK hs hp L hi hl H hd ho hv)

theorem composition_of_frozen_velocity (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hl : LowRep K T P) (H : LowLaws K T P)
    (hv : Velocities K (VolterraTop.frozen T)) (hr : VolterraTop.HighRep K T P)
    (hd : Duality K T P) (ho : StressOutputs K T) :
    Composition K T :=
  composition hK hs hp L hi hl H
    (highStokes_of_frozen_velocity hK hs hp L hi hl H hd ho hv) hr hd ho

end Finn.VolterraRestart
