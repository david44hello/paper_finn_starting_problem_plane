-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ClassicalData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ClassicalCompose

open ClassicalData FixedDomain Window VolterraSpace

/-! For the raw Stokes family both clocks measure the same elapsed time.
On the high side, test the two lags against a low-exponent velocity in
reverse order. Only the projected tests need a classical gradient. -/

variable {K : Set Plane} {D : FixedDomain.Data} {a p q s m t u v : ℝ}
  {f g : Field} {F : Force} {h : Speed}

private theorem raw_flow (D : FixedDomain.Data) (b : Bool) (a : ℝ) (h : Speed) (t s : ℝ) :
    flow D.raw b a h t s = D.stokesAt a (t-s) := by
  cases b <;> simp only [flow, Data.raw, Bool.false_eq_true, ↓reduceIte, neg_sub_neg]

private theorem raw_stokes (H : Fixed K D) : Stokes K D.raw := by
  refine uniform_stokes H.body ?_ H.estimates
  intro a ha s t _ q _ f _ _ y _
  simp only [pull, Data.raw, Data.stokesAt, inv_smul_smul₀ ha.1.ne']

private theorem project_good (H : Fixed K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hp : 1 < p) (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a))) :
    Good (exterior K a) p (D.projection a g) := by
  obtain ⟨_, _, hP⟩ := uniform_projection (D.projectionScaling H.body H.normal) H.bound p hp
  obtain ⟨hm, hs, _⟩ := hP a ha g hg
  exact ⟨hm, hs⟩

private theorem low_good (H : Fixed K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hp : 1 < p) (hp' : p ≤ 2) (hu : 0 < u) (hf : Good (exterior K a) p f) :
    Good (exterior K a) p (D.stokesAt a u f) := by
  constructor
  · simpa only [Data.raw, sub_zero, component, Bool.false_eq_true, ↓reduceIte] using
      component_mem (raw_stokes H) hp hp' ha hf hu false 0
  · simpa only [Data.raw, sub_zero] using (H.restart a ha p hp hp').solenoidal u hu f hf

private theorem low_restart (H : Fixed K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hp : 1 < p) (hp' : p ≤ 2) (hu : 0 < u) (hv : 0 < v)
    (hf : Good (exterior K a) p f) :
    D.stokesAt a (u+v) f =ᵐ[dx (exterior K a)] D.stokesAt a v (D.stokesAt a u f) := by
  simpa only [Data.raw, sub_zero, component, Bool.false_eq_true, ↓reduceIte] using
    ((H.restart a ha p hp hp').semigroup u v hu hv f hf false 0).symm

/-- The test from the final interval is solenoidal, so its projection
can be inserted at the split time without changing the earlier output. -/
private theorem projected_restart (H : Fixed K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hp : 1 < p) (hp' : p ≤ 2) (hsm : s < m) (hmt : m < t)
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a))) :
    vel D a (t-s) g =ᵐ[dx (exterior K a)] vel D a (m-s) (vel D a (t-m) g) := by
  have hpg := project_good H ha hp hg
  have hw := low_good H ha hp hp' (sub_pos.mpr hmt) hpg
  have he := low_restart H ha hp hp' (sub_pos.mpr hmt) (sub_pos.mpr hsm) hpg
  rw [sub_add_sub_cancel] at he
  refine he.trans ?_
  simpa only [Data.raw, sub_zero, component, Bool.false_eq_true, ↓reduceIte, vel] using
    ((H.restart a ha p hp hp').projected (m-s) (sub_pos.mpr hsm) _ _ hw
      EventuallyEq.rfl false 0).symm

private theorem high_good (H : Fixed K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hq : 2 ≤ q) (hu : 0 < u) (hf : Good (exterior K a) q f) :
    Good (exterior K a) q (D.stokesAt a u f) := by
  obtain ⟨hs, he⟩ := H.velocity a ha u hu q hq f hf.1 hf.2
  have hm := (H.extension a ha u hu q (one_lt_two.trans_le hq) f hf.1).1
  exact ⟨hm.ae_eq he.symm, hs⟩

private theorem stress_good (H : Fixed K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hq : 2 ≤ q) (hst : s < t) (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    Good (exterior K a) q (D.stress a t s F) := by
  obtain ⟨hm, hs, _⟩ := H.divergence a ha s t hst q hq F hF
  exact ⟨hm, hs⟩

private theorem velocity_pairing (H : Fixed K D) (hd : Duality K D.raw D.projection)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hst : s < t) (hq : 2 ≤ q)
    (hf : Good (exterior K a) q f)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    pairing (exterior K a) (D.stokesAt a (t-s) f) g =
      pairing (exterior K a) f (vel D a (t-s) g) := by
  let := (Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)).ennrealOfReal
  have hi := Finn.Tested.integrable_inner (high_good H ha hq (sub_pos.mpr hst) hf).1 hg
  simpa only [raw_flow, neg_sub_neg, vel] using
    (hd a ha h hh s t hst q hq q le_rfl g hg).1 false f hf hi

/-- Both sides of stress duality are genuine integrals. The derivative
components at the conjugate exponent come from the scaled Stokes bound. -/
private theorem stress_pairing (H : Fixed K D) (hd : Duality K D.raw D.projection)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hst : s < t) (hq : 2 ≤ q)
    (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    let Ω := exterior K a
    let G := grad (vel D a (t-s) g)
    Integrable (fun x => pair (F x) (G x)) (dx Ω) ∧
      pairing Ω (D.stress a t s F) g = -(∫ x, pair (F x) (G x) ∂dx Ω) := by
  intro Ω G
  have hqp := Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)
  let := hqp.ennrealOfReal
  have hi := Finn.Tested.integrable_inner (stress_good H ha hq hst hF).1 hg
  refine ⟨?_, (hd a ha h hh s t hst q hq q le_rfl g hg).2 F hF hi⟩
  refine integrable_finsetSum _ fun i _ =>
    Finn.Tested.integrable_inner (q := ENNReal.ofReal (Real.conjExponent q)) (hF.eval i) ?_
  simpa only [G, grad, vel, Ω, Data.raw, sub_zero, component, ↓reduceIte] using
    component_mem (raw_stokes H) hqp.symm.lt (conj_le_two hq) ha
      (project_good H ha hqp.symm.lt hg) (sub_pos.mpr hst) true i

/-- Identify the whole output f from its tests against the final lag
acting backwards on a probe. The split output w is a velocity in both cases. -/
private theorem restart_of_tests (H : Fixed K D) (hd : Duality K D.raw D.projection)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hmt : m < t) (hq : 2 ≤ q)
    {w : Field} (hf : MemLp f (ENNReal.ofReal q) (dx (exterior K a)))
    (hw : Good (exterior K a) q w)
    (he : ∀ g, MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) →
      pairing (exterior K a) f g = pairing (exterior K a) w (vel D a (t-m) g)) :
    f =ᵐ[dx (exterior K a)] D.stokesAt a (t-m) w := by
  have : IsLocallyFiniteMeasure (dx (exterior K a)) := by unfold dx; infer_instance
  have hq₁ := (exponent_fact (one_lt_two.trans_le hq)).out
  have hu := high_good H ha hq (sub_pos.mpr hmt) hw
  apply Holder.ae_of_tests (VolterraBridge.open_domain H.body a)
    (hf.locallyIntegrable hq₁) (hu.1.locallyIntegrable hq₁)
  intro g hg
  have hm : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  exact (he g hm).trans (velocity_pairing H hd ha hh hmt hq hw hm).symm

private theorem high_restart (H : Fixed K D) (hd : Duality K D.raw D.projection)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hsm : s < m) (hmt : m < t)
    (hq : 2 ≤ q) (hf : Good (exterior K a) q f) :
    D.stokesAt a (t-s) f =ᵐ[dx (exterior K a)]
      D.stokesAt a (t-m) (D.stokesAt a (m-s) f) := by
  have hst := hsm.trans hmt
  refine restart_of_tests H hd ha hh hmt hq (high_good H ha hq (sub_pos.mpr hst) hf).1
    (high_good H ha hq (sub_pos.mpr hsm) hf) ?_
  intro g hg
  have hp := (Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)).symm.lt
  have hw := (H.extension a ha (t-m) (sub_pos.mpr hmt) _ hp g hg).1
  rw [velocity_pairing H hd ha hh hst hq hf hg, velocity_pairing H hd ha hh hsm hq hf hw]
  apply integral_congr_ae
  filter_upwards [projected_restart H ha hp (conj_le_two hq) hsm hmt hg] with x hx
  exact congrArg (inner ℝ (f x)) hx

private theorem stress_restart (H : Fixed K D) (hd : Duality K D.raw D.projection)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hsm : s < m) (hmt : m < t)
    (hq : 2 ≤ q) (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    D.stress a t s F =ᵐ[dx (exterior K a)] D.stokesAt a (t-m) (D.stress a m s F) := by
  have hst := hsm.trans hmt
  refine restart_of_tests H hd ha hh hmt hq (stress_good H ha hq hst hF).1
    (stress_good H ha hq hsm hF) ?_
  intro g hg
  have hp := (Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)).symm.lt
  have hp' := conj_le_two hq
  have hw := (H.extension a ha (t-m) (sub_pos.mpr hmt) _ hp g hg).1
  have he := VolterraRestart.gradient_congr (VolterraBridge.open_domain H.body a)
    (H.interior a ha (t-s) (sub_pos.mpr hst) _ hp hp' g hg).continuousOn
    (H.interior a ha (m-s) (sub_pos.mpr hsm) _ hp hp' _ hw).continuousOn
    (projected_restart H ha hp hp' hsm hmt hg)
  rw [(stress_pairing H hd ha hh hst hq hF hg).2, (stress_pairing H hd ha hh hsm hq hF hw).2]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [he] with x hx
  exact congrArg (pair (F x)) hx

/-- The scaled Stokes maps propagate velocity in both clock orientations,
and propagate the divergence response by a subsequent velocity step. -/
theorem composition {K : Set Plane} {D : FixedDomain.Data} (H : ClassicalData.Fixed K D)
    (hd : Window.Duality K D.raw D.projection) : Window.Composition K D.raw := by
  constructor
  · intro b q hq a ha h hh s m hsm f hf
    change Good (exterior K a) q f at hf
    simp only [velocity, raw_flow]
    rcases le_or_gt q 2 with hq' | hq'
    · have hw := low_good H ha hq hq' (sub_pos.mpr hsm) hf
      refine ⟨hw.1.aestronglyMeasurable, hw.2, fun t hmt => ?_⟩
      have he := low_restart H ha hq hq' (sub_pos.mpr hsm) (sub_pos.mpr hmt) hf
      rw [add_comm, sub_add_sub_cancel] at he
      exact he
    · have hw := high_good H ha hq'.le (sub_pos.mpr hsm) hf
      exact ⟨hw.1.aestronglyMeasurable, hw.2, fun _ hmt =>
        high_restart H hd ha hh hsm hmt hq'.le hf⟩
  · intro q hq a ha h hh s m hsm F hF
    have hw := stress_good H ha hq hsm hF
    exact ⟨hw.1.aestronglyMeasurable, hw.2, fun _ hmt => stress_restart H hd ha hh hsm hmt hq hF⟩

end Finn.ClassicalCompose
