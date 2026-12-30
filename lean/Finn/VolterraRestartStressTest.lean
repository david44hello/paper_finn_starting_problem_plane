-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraRestartStressBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraRestart

open Window VolterraSpace VolterraBridge

/-! The first subinterval transports a stress by testing it against
the adjoint velocity from the second subinterval. Local spatial C¹
regularity identifies the gradients after the adjoint restart. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a p q s m t : ℝ} {h : Speed} {f g : Field} {F : Force}

theorem gradient_congr (ho : IsOpen Ω)
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) (he : f =ᵐ[dx Ω] g) :
    grad f =ᵐ[dx Ω] grad g := by
  have h := agree_of_eqOn ho (Measure.eqOn_open_of_ae_eq he ho hf hg)
  filter_upwards [ae_all_iff.mpr (fun i => h true i)] with y hy
  exact funext hy

/-- The same low-exponent constraints hold on the reflected clock. -/
theorem adjoint_good (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hr : LowRep K T P) (H : LowLaws K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hst : s < t)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hg : Good (exterior K a) p g) :
    Good (exterior K a) p (T.adjoint a h t s g) := by
  simpa only [flow, ↓reduceIte, neg_neg] using
    flow_good hs hp L hr (H a ha p hp₁ hp₂) true hp₁ hp₂ ha hh (neg_lt_neg hst) hg

theorem adjoint_cont (hi : Interior K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hg : Good (exterior K a) p g) :
    ContinuousOn (T.adjoint a h t s g) (exterior K a) := by
  simpa only [flow, ↓reduceIte, neg_neg] using
    (hi true a ha h hh (-t) (-s) (neg_lt_neg hst) p hp₁ hp₂ g hg).continuousOn

/-- Insert the projection at the intermediate time. The projection
law is needed only on the low-exponent solenoidal adjoint output.
Equality in the open fluid transfers to both classical derivatives. -/
theorem gradient_restart (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hv : Propagates K T (velocity T true) true p)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hsm : s < m) (hmt : m < t)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hg : Good (exterior K a) p g) :
    grad (T.adjoint a h t s g) =ᵐ[dx (exterior K a)]
      grad (T.adjoint a h m s (P a (T.adjoint a h t m g))) := by
  let w := T.adjoint a h t m g
  have hw : Good (exterior K a) p w := adjoint_good hs hp L hr H ha hh hmt hp₁ hp₂ hg
  obtain ⟨_,_,hP⟩ := hp p hp₁
  obtain ⟨hm,hsol,_⟩ := hP a ha w hw.1
  have hcont := adjoint_cont hi ha hh hsm hp₁ hp₂ (g := P a w) ⟨hm,hsol⟩
  refine gradient_congr (open_domain hK a)
    (adjoint_cont hi ha hh (hsm.trans hmt) hp₁ hp₂ hg) hcont ?_
  have hstep := (hv a ha h hh (-t) (-m) (neg_lt_neg hmt) g hg).2.2 (-s) (neg_lt_neg hsm)
  have hfix := flow_projected hs hp L hr (H a ha p hp₁ hp₂)
    true hp₁ hp₂ ha hh (neg_lt_neg hsm) hw EventuallyEq.rfl
  simp only [velocity, flow, ↓reduceIte, neg_neg] at hstep hfix
  exact hstep.trans hfix.symm

private theorem inner_integrable (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) (dx Ω))
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx Ω)) :
    Integrable (fun y => inner ℝ (f y) (g y)) (dx Ω) := by
  let := (Real.HolderConjugate.conjExponent hq).ennrealOfReal
  exact memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hf hg)

/-- The gradient pairing in the stress duality formula is absolutely
integrable. In particular its sign and value are genuine integral data. -/
theorem stress_pair_integrable (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hst : s < t)
    (hq : 2 ≤ q) (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    Integrable (fun y => pair (F y) (grad (T.adjoint a h t s (P a g)) y))
      (dx (exterior K a)) := by
  have hq₁ := one_lt_two.trans_le hq
  have hqp := Real.HolderConjugate.conjExponent hq₁
  have ht := sub_pos.mpr hst
  obtain ⟨_,_,hP⟩ := hp _ hqp.symm.lt
  obtain ⟨hm,hsol,_⟩ := hP a ha g hg
  obtain ⟨_,_,hG⟩ := adjoint_diagonal hK hs hp L hi hr ht hqp.symm.lt (conj_le_two hq)
  have hfin := (hG a ha h hh s t ⟨ht,le_rfl⟩ _ ⟨hm,hsol⟩).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.eLpNorm_lt_top)
  refine integrable_finsetSum _ fun i _ => inner_integrable hq₁ (hF.eval i) ?_
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hqp.symm.pos).ne').mpr
    ((dx_norm_le i _ _ _).trans_lt hfin)

/-- Tested restart at the intermediate time m. The same tensor F is
paired with the two equal gradients. Neither interval assumes a stress
propagation law. -/
theorem stress_pairing (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T)
    (hv : Propagates K T (velocity T true) true (Real.conjExponent q))
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hsm : s < m) (hmt : m < t)
    (hq : 2 ≤ q) (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    let Ω := exterior K a
    let w := T.adjoint a h t m (P a g)
    Integrable (fun y => inner ℝ (T.divergence a h t s F y) (g y)) (dx Ω) ∧
    Integrable (fun y => inner ℝ (T.divergence a h m s F y) (w y)) (dx Ω) ∧
    pairing Ω (T.divergence a h t s F) g = pairing Ω (T.divergence a h m s F) w := by
  intro Ω w
  have hq₁ := one_lt_two.trans_le hq
  have hp₁ := (Real.HolderConjugate.conjExponent hq₁).symm.lt
  have hp₂ := conj_le_two hq
  obtain ⟨_,_,hP⟩ := hp _ hp₁
  obtain ⟨hm,hsol,_⟩ := hP a ha g hg
  have hpg : Good Ω (Real.conjExponent q) (P a g) := ⟨hm,hsol⟩
  have hw := adjoint_good hs hp L hr H ha hh hmt hp₁ hp₂ hpg
  have hg' := gradient_restart hK hs hp L hi hr H hv ha hh hsm hmt hp₁ hp₂ hpg
  have hst := hsm.trans hmt
  have i₁ := inner_integrable hq₁ (stress_mem hK hs hp L hi hr hd ho hq ha hh hst hF) hg
  have i₂ := inner_integrable hq₁ (stress_mem hK hs hp L hi hr hd ho hq ha hh hsm hF) hw.1
  refine ⟨i₁,i₂,?_⟩
  rw [(hd a ha h hh s t hst q hq q le_rfl g hg).2 F hF i₁,
    (hd a ha h hh s m hsm q hq q le_rfl w hw.1).2 F hF i₂]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [hg'] with y hy
  exact congrArg (pair (F y)) hy

end Finn.VolterraRestart
