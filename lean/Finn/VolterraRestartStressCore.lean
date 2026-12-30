-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraRestartStressTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraRestart

open Window VolterraSpace VolterraBridge

/-! Section 2. Recover stress composition by duality. The first lag
has an L^q stress output. For the forward step from there it suffices
to know measurability, since a test of the difference also tests the
forward output whenever the pairing with the difference is integrable. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q s m t : ℝ} {h : Speed} {f g : Field} {F : Force}

private theorem eq_of_test (hq : 1 < q) (hf : MemLp f (ENNReal.ofReal q) (dx Ω))
    (hg : AEStronglyMeasurable g (dx Ω))
    (he : ∀ v, MemLp v (ENNReal.ofReal (Real.conjExponent q)) (dx Ω) →
      Integrable (fun y => inner ℝ (g y) (v y)) (dx Ω) → pairing Ω f v = pairing Ω g v) :
    f =ᵐ[dx Ω] g := by
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have hqp := Real.HolderConjugate.conjExponent hq
  let := hqp.ennrealOfReal
  have hz : eLpNorm (f-g) (ENNReal.ofReal q) (dx Ω) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply norm_le_of_test hqp (hf.aestronglyMeasurable.sub hg)
    intro v hv hd
    have hi : Integrable (fun y => inner ℝ (f y) (v y)) (dx Ω) :=
      memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hf hv)
    have hj : Integrable (fun y => inner ℝ (g y) (v y)) (dx Ω) := by
      simp only [Pi.sub_apply, inner_sub_left] at hd
      simpa only [Pi.sub_def, sub_sub_cancel] using hi.sub hd
    have hp : pairing Ω (f-g) v = pairing Ω f v - pairing Ω g v := by
      simp only [pairing, Pi.sub_apply, inner_sub_left, integral_sub hi hj]
    change ‖pairing Ω (f-g) v‖ₑ ≤ _
    rw [hp, he v hv hj, sub_self, eNorm_zero, zero_mul]
  have h := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hqp.pos).ne').mp hz
  filter_upwards [h] with y hy
  exact sub_eq_zero.mp hy

/-- Restart the divergence response at m. Only the adjoint branch at
q' needs to propagate. The forward branch at q supplies measurability
at the second step, and no stress restart occurs among the hypotheses. -/
theorem stress_restart_of_measurable (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T)
    (hv : Propagates K T (velocity T true) true (Real.conjExponent q)) (hq : 2 ≤ q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hsm : s < m) (hmt : m < t)
    (hm : ∀ u, Good (exterior K a) q u →
      AEStronglyMeasurable (T.forward a h t m u) (dx (exterior K a)))
    (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    T.divergence a h t s F =ᵐ[dx (exterior K a)]
      T.forward a h t m (T.divergence a h m s F) := by
  have hq₁ := one_lt_two.trans_le hq
  have hfirst : Good (exterior K a) q (T.divergence a h m s F) :=
    ⟨stress_mem hK hs hp L hi hr hd ho hq ha hh hsm hF, (ho q hq a ha h hh s m hsm F hF).2⟩
  have hwhole := stress_mem hK hs hp L hi hr hd ho hq ha hh (hsm.trans hmt) hF
  refine eq_of_test hq₁ hwhole (hm _ hfirst) ?_
  intro g hg hint
  have he := (stress_pairing hK hs hp L hi hr H hd ho hv
    ha hh hsm hmt hq hF hg).2.2
  have hu := (hd a ha h hh m t hmt q hq q le_rfl g hg).1 false _ hfirst hint
  simp only [flow, Bool.false_eq_true, Bool.not_false, ↓reduceIte, neg_neg] at hu
  exact he.trans hu.symm

theorem stress_restart (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T)
    (hv : Velocities K T) (hq : 2 ≤ q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hsm : s < m) (hmt : m < t)
    (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    T.divergence a h t s F =ᵐ[dx (exterior K a)]
      T.forward a h t m (T.divergence a h m s F) := by
  have hq₁ := one_lt_two.trans_le hq
  have hqp := (Real.HolderConjugate.conjExponent hq₁).symm.lt
  exact stress_restart_of_measurable hK hs hp L hi hr H hd ho (hv true _ hqp)
    hq ha hh hsm hmt (fun u hu => (hv false q hq₁ a ha h hh m t hmt u hu).1) hF

/-- The stress half of Window.Composition, including the endpoint q = 2. -/
theorem stress_propagates (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T)
    (hv : Velocities K T) (hq : 2 ≤ q) :
    Propagates K T (stress T) false q := by
  intro a ha h hh s m hsm F hF
  obtain ⟨hm,hsol⟩ := ho q hq a ha h hh s m hsm F hF
  exact ⟨hm,hsol,fun _ hmt => stress_restart hK hs hp L hi hr H hd ho hv hq ha hh hsm hmt hF⟩

theorem composition_of_velocities (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T)
    (hv : Velocities K T) : Composition K T :=
  ⟨hv,fun _ hq => stress_propagates hK hs hp L hi hr H hd ho hv hq⟩

/-- Supply even the stress part of the frozen composition law without
assuming it. The reflected low branch is already constructed. At speed
zero the second forward step is measurable by the Stokes estimates. -/
theorem frozen_stress (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T)
    (hq : 2 ≤ q) :
    Propagates K (VolterraTop.frozen T) (stress (VolterraTop.frozen T)) false q := by
  intro a ha _ _ s m hsm F hF
  have h0 : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨hmeas,hsol⟩ := ho q hq a ha 0 h0 s m hsm F hF
  refine ⟨hmeas,hsol,fun t hmt => ?_⟩
  have hq₁ := one_lt_two.trans_le hq
  have hqp := (Real.HolderConjugate.conjExponent hq₁).symm.lt
  have hv := propagates hs hp L hr H true hqp (conj_le_two hq)
  refine stress_restart_of_measurable hK hs hp L hi hr H hd ho hv hq ha h0 hsm hmt ?_ hF
  intro u hu
  rcases hq.eq_or_lt with h|h
  · exact (flow_good hs hp L hr (H a ha q hq₁ h.ge) false hq₁ h.ge ha h0 hmt hu).1.aestronglyMeasurable
  · obtain ⟨_,_,hS⟩ := hs.2 q h
    exact aestronglyMeasurable_of_eLpNorm_lt_top ((hS a ha m t hmt u hu.1 hu.2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top))

theorem frozen_composition (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T)
    (hv : Velocities K (VolterraTop.frozen T)) :
    Composition K (VolterraTop.frozen T) :=
  ⟨hv,fun _ hq => frozen_stress hK hs hp L hi hr H hd ho hq⟩

/-- The high-exponent time translation laws follow by testing against
the low-exponent projected Stokes family. The derivative components of
LowStokes.lag give precisely the column identity. -/
theorem autonomous (L : LowStokes K T P) (S : VolterraTop.Laws K T P) :
    VolterraTop.Autonomous K T := by
  have h0 : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl,zero_le_one⟩⟩
  constructor
  · intro a ha q hq s t hst f hf
    have hq₁ := one_lt_two.trans hq
    have hqp := Real.HolderConjugate.conjExponent hq₁
    let := hqp.ennrealOfReal
    obtain ⟨_,_,hS⟩ := S.diagonal hq
    have hm (u v : ℝ) (huv : u < v) :
        MemLp (T.forward a 0 v u f) (ENNReal.ofReal q) (dx (exterior K a)) :=
      (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hqp.pos).ne').mpr
        (((hS a ha u v huv f hf.1).1 hf.2).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top))
    have ht := sub_pos.mpr hst
    refine eq_of_test hq₁ (hm s t hst) (hm 0 _ ht).aestronglyMeasurable ?_
    intro g hg hint
    have hi := memLp_one_iff_integrable.mp
      ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 (hm s t hst) hg)
    have h₁ := (S.duality a ha 0 h0 s t hst q hq.le q le_rfl g hg).1 false f hf hi
    have h₂ := (S.duality a ha 0 h0 0 (t-s) ht q hq.le q le_rfl g hg).1 false f hf hint
    simp only [flow, VolterraTop.frozen, Bool.false_eq_true, Bool.not_false,
      ↓reduceIte, neg_neg] at h₁ h₂
    rw [h₁,h₂]
    have he := L.lag a ha _ hqp.symm.lt (conj_le_two hq.le) s t hst g g hg
      EventuallyEq.rfl false 0
    apply integral_congr_ae
    filter_upwards [he] with y hy
    exact congrArg (inner ℝ (f y)) hy.symm
  · intro a ha q hq s t hst f hf
    have hq₁ := one_lt_two.trans hq
    have hqp := Real.HolderConjugate.conjExponent hq₁
    let := hqp.ennrealOfReal
    have ht := sub_pos.mpr hst
    have hm := S.column_mem hq ha hst hf
    refine eq_of_test hq₁ hm (S.column_mem hq ha ht hf).aestronglyMeasurable ?_
    intro g hg hint
    have hi := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hm hg)
    have hF := (column_size _ _ _ hf).1
    have h₁ := (S.duality a ha 0 h0 s t hst q hq.le q le_rfl g hg).2 _ hF hi
    have h₂ := (S.duality a ha 0 h0 0 (t-s) ht q hq.le q le_rfl g hg).2 _ hF hint
    simp only [VolterraTop.frozen] at h₁ h₂
    rw [h₁,h₂]
    apply congrArg Neg.neg
    apply integral_congr_ae
    have he := L.lag a ha _ hqp.symm.lt (conj_le_two hq.le) s t hst g g hg
      EventuallyEq.rfl true
    filter_upwards [ae_all_iff.mpr he] with y hy
    exact congrArg (pair (column f y)) (funext hy).symm

/-- Full composition of the drift evolution from the two Volterra
velocity constructions. Only the frozen family has prior composition. -/
theorem composition (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hl : LowRep K T P) (H : LowLaws K T P)
    (S : VolterraTop.HighStokes K T P) (hr : VolterraTop.HighRep K T P)
    (hd : Duality K T P) (ho : StressOutputs K T) :
    Composition K T :=
  composition_of_velocities hK hs hp L hi hl H hd ho
    (velocities hs hp L hl H S hr (autonomous L (S.laws hs hp)))

end Finn.VolterraRestart
