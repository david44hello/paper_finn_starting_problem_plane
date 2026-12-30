-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraRestartStressFrozen

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraRestart

open Window VolterraSpace VolterraBridge

/-! Auxiliary zero-speed velocities for the high stress construction.
The low branch annihilates projected gradient tests by L² duality.
This gives the high-exponent solenoidal constraint, while testing
against low velocities yields the diagonal bound and the semigroup. -/

open VolterraTop (frozen)

variable {K Ω : Set Plane} {T : Evolution} {P : Projection} {a p q s m t : ℝ}
  {h : Speed} {b : Bool} {f g : Field}

private theorem zero_drift : MeasurableSpeed 0 :=
  ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩

private theorem frozen_match (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hst : s < t) (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hf : Good (exterior K a) p f) (b : Bool) (h : Speed) :
    flow (frozen T) b a h t s f =ᵐ[dx (exterior K a)] flow T b a 0 t s f := by
  cases b
  · exact EventuallyEq.rfl
  · exact (zero_agree hK hs hp L hi hr ha (neg_lt_neg hst) hp₁ hp₂ hf false 0).symm

/-- Both orientations of the frozen family inherit the low branch
restart, for an arbitrary representative of the intermediate datum. -/
theorem frozen_low (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hsm : s < m)
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hf : Good (exterior K a) p f)
    (b : Bool) (h : Speed) :
    let w := flow (frozen T) b a h m s f
    Good (exterior K a) p w ∧
    ∀ t > m, ∀ g, g =ᵐ[dx (exterior K a)] w →
      flow (frozen T) b a h t s f =ᵐ[dx (exterior K a)] flow (frozen T) b a h t m (P a g) ∧
      flow (frozen T) b a h t s f =ᵐ[dx (exterior K a)] flow (frozen T) b a h t m g := by
  intro w
  let Ω := exterior K a
  let u := flow T b a 0 m s f
  have Hq := H a ha p hp₁ hp₂
  have hu : Good Ω p u := flow_good hs hp L hr Hq b hp₁ hp₂ ha zero_drift hsm hf
  have he := frozen_match hK hs hp L hi hr ha hsm hp₁ hp₂ hf b h
  have transport {g : Field} (hg : g =ᵐ[dx Ω] u) : Good Ω p g := by
    refine ⟨hu.1.ae_eq hg.symm,fun φ hφ => ?_⟩
    refine Eq.trans (integral_congr_ae ?_) (hu.2 φ hφ)
    filter_upwards [hg] with y hy
    rw [hy]
  refine ⟨transport he,?_⟩
  intro t hmt g hg
  have hgu := hg.trans he
  have hgood := transport hgu
  obtain ⟨_,_,hP⟩ := hp p hp₁
  obtain ⟨hm,hsol,_⟩ := hP a ha g hgood.1
  have hpg : Good Ω p (P a g) := ⟨hm,hsol⟩
  have hv := (propagates hs hp L hr H b hp₁ hp₂ a ha 0 zero_drift s m hsm f hf).2.2 t hmt
  have h₁ := flow_projected hs hp L hr Hq b hp₁ hp₂ ha zero_drift hmt hu hgu
  have h₂ := flow_projected hs hp L hr Hq b hp₁ hp₂ ha zero_drift hmt hgood EventuallyEq.rfl
  have hfull := (frozen_match hK hs hp L hi hr ha (hsm.trans hmt) hp₁ hp₂ hf b h).trans
    (hv.trans h₁.symm)
  exact ⟨hfull.trans (frozen_match hK hs hp L hi hr ha hmt hp₁ hp₂ hpg b h).symm,
    hfull.trans (h₂.trans (frozen_match hK hs hp L hi hr ha hmt hp₁ hp₂ hgood b h).symm)⟩

def scalarGradient (φ : Plane → ℝ) : Field :=
  fun y => WithLp.toLp 2 fun i => Dx i φ y

theorem scalarGradient_mem {φ : Plane → ℝ} (hφ : SmoothTest univ φ) (p : ℝ≥0∞) :
    MemLp (scalarGradient φ) p (dx Ω) := by
  apply memLp_piLp_iff.mpr
  intro i
  have hc : Continuous (Dx i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hc.memLp_of_hasCompactSupport (μ := volume) (hφ.2.1.fderiv_apply ℝ (axis i))).restrict _

theorem scalarGradient_pair (Ω : Set Plane) (f : Field) (φ : Plane → ℝ) :
    pairing Ω f (scalarGradient φ) = ∫ y, ∑ i, f y i * Dx i φ y ∂dx Ω := by
  simp [pairing, scalarGradient, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The observation of a gradient by any good L² orbit vanishes.
Apply this to the propagated projected gradient itself in the opposite
direction. No annihilation law is assumed for the projection. -/
theorem gradient_image_zero (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hr : LowRep K T P) (H : LowLaws K T P)
    (hd : Duality K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (b : Bool)
    {φ : Plane → ℝ} (hφ : SmoothTest univ φ) :
    flow T (!b) a h (-s) (-t) (P a (scalarGradient φ)) =ᵐ[dx (exterior K a)] 0 := by
  let Ω := exterior K a
  let g := scalarGradient φ
  let v := flow T (!b) a h (-s) (-t) (P a g)
  have hg : MemLp g (ENNReal.ofReal 2) (dx Ω) := scalarGradient_mem hφ _
  obtain ⟨_,_,hP⟩ := hp 2 (by norm_num)
  obtain ⟨hm,hsol,_⟩ := hP a ha g hg
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hgood : Good Ω 2 v := flow_good hs hp L hr (H a ha 2 h₂ le_rfl)
    (!b) h₂ le_rfl ha hh (neg_lt_neg hst) ⟨hm,hsol⟩
  have hf := flow_good hs hp L hr (H a ha 2 h₂ le_rfl) b h₂ le_rfl ha hh hst hgood
  have hp' : MemLp g (ENNReal.ofReal (Real.conjExponent 2)) (dx Ω) := scalarGradient_mem hφ _
  let := (Real.HolderConjugate.conjExponent h₂).ennrealOfReal
  have hint := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hf.1 hp')
  have he := (hd a ha h hh s t hst 2 le_rfl 2 le_rfl g hp').1 b v hgood hint
  have hz : pairing Ω v v = 0 :=
    he.symm.trans ((scalarGradient_pair _ _ φ).trans (hf.2 φ hφ))
  have hv : MemLp v 2 (dx Ω) := by simpa using! hgood.1
  have hzero : inner ℝ (hv.toLp v) (hv.toLp v) = 0 := by
    rw [L2.inner_def, ← hz]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with y hy
    rw [hy]
  exact hv.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp (inner_self_eq_zero.mp hzero))

/-- Diagonal high-velocity membership for zero speed from the
infinity estimate and low-side duality alone. -/
theorem frozen_high_mem (hs : Stokes K T) (hp : Helmholtz K P)
    (hd : Duality K (frozen T) P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hst : s < t) (hq : 2 < q) (hf : Good (exterior K a) q f) :
    MemLp (T.forward a 0 t s f) (ENNReal.ofReal q) (dx (exterior K a)) := by
  let Ω := exterior K a
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have hqp := Real.HolderConjugate.conjExponent (one_lt_two.trans hq)
  obtain ⟨_,_,hinf⟩ := hs.2 q hq
  have hm := aestronglyMeasurable_of_eLpNorm_lt_top ((hinf a ha s t hst f hf.1 hf.2).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top))
  obtain ⟨A,_,hS⟩ := hs.1 false _ hqp.symm.lt _ le_rfl (conj_le_two hq.le)
  obtain ⟨B,_,hP⟩ := hp _ hqp.symm.lt
  let D := ENNReal.ofReal (A * decay (t-s) (Real.conjExponent q)
    (ENNReal.ofReal (Real.conjExponent q)) (loss false))
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hqp.pos).ne']
  refine lt_of_le_of_lt (b := eLpNorm f (ENNReal.ofReal q) (dx Ω) * (D * ENNReal.ofReal B))
    (norm_le_of_test hqp hm ?_) (ENNReal.mul_lt_top hf.1.eLpNorm_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  intro g hg hint
  obtain ⟨hm',hs',hb⟩ := hP a ha g hg
  have hw : eLpNorm (T.forward a 0 t s (P a g)) (ENNReal.ofReal (Real.conjExponent q)) (dx Ω)
      ≤ D * eLpNorm (P a g) (ENNReal.ofReal (Real.conjExponent q)) (dx Ω) :=
    hS a ha s t hst _ hm' hs'
  have hfin := hw.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm'.eLpNorm_lt_top)
  have he := (hd a ha 0 zero_drift s t hst q hq.le q le_rfl g hg).1 false f hf hint
  simp only [flow, frozen, Bool.false_eq_true, ↓reduceIte, Bool.not_false, neg_neg] at he
  change ‖pairing Ω (T.forward a 0 t s f) g‖ₑ ≤ _
  rw [he, mul_assoc, mul_assoc]
  exact (pairing_le hqp hf.1 hfin).trans (mul_le_mul_right (hw.trans (mul_le_mul_right hb _)) _)

theorem frozen_high_good (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hq : 2 < q)
    (hf : Good (exterior K a) q f) (b : Bool) :
    Good (exterior K a) q (flow (frozen T) b a h t s f) := by
  let Ω := exterior K a
  have hfd := frozen_duality hK hs hp L hi hr hd
  have hm : MemLp (flow (frozen T) b a h t s f) (ENNReal.ofReal q) (dx Ω) := by
    cases b
    · exact frozen_high_mem hs hp hfd ha hst hq hf
    · exact frozen_high_mem hs hp hfd ha (neg_lt_neg hst) hq hf
  refine ⟨hm,fun φ hφ => ?_⟩
  let g := scalarGradient φ
  have hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx Ω) := scalarGradient_mem hφ _
  let := (Real.HolderConjugate.conjExponent (one_lt_two.trans hq)).ennrealOfReal
  have hint := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hm hg)
  have he := (hfd a ha h hh s t hst q hq.le q le_rfl g hg).1 b f hf hint
  obtain ⟨_,_,hP⟩ := hp 2 (by norm_num)
  obtain ⟨hm',hsol,_⟩ := hP a ha g (scalarGradient_mem hφ _)
  have hpg : Good Ω 2 (P a g) := ⟨hm',hsol⟩
  have hz := (frozen_match hK hs hp L hi hr ha (neg_lt_neg hst)
    (by norm_num) le_rfl hpg (!b) h).trans
      (gradient_image_zero hs hp L hr H hd ha zero_drift hst b hφ)
  refine (scalarGradient_pair Ω _ φ).symm.trans (he.trans ?_)
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with y hy
  simp only [hy, Pi.zero_apply, inner_zero_right]

private theorem frozen_high_test (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hq : 2 < q)
    (hf : Good (exterior K a) q f) (b : Bool)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    pairing (exterior K a) (flow (frozen T) b a h t s f) g =
      pairing (exterior K a) f (flow (frozen T) (!b) a h (-s) (-t) (P a g)) := by
  let := (Real.HolderConjugate.conjExponent (one_lt_two.trans hq)).ennrealOfReal
  have hm := (frozen_high_good hK hs hp L hi hr H hd ha hh hst hq hf b).1
  have hint := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hm hg)
  exact (frozen_duality hK hs hp L hi hr hd a ha h hh s t hst q hq.le q le_rfl g hg).1 b f hf hint

/-- Composition of high velocities at zero speed follows by applying
the low projected restart to the dual test, in reverse order. -/
theorem frozen_high (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (b : Bool) (hq : 2 < q) :
    Propagates K (frozen T) (velocity (frozen T) b) b q := by
  intro a ha h hh s m hsm f hf
  let := exponent_fact (one_lt_two.trans hq)
  let Ω := exterior K a
  have hq₁ := one_lt_two.trans hq
  have hqp := Real.HolderConjugate.conjExponent hq₁
  have hw := frozen_high_good hK hs hp L hi hr H hd ha hh hsm hq hf b
  refine ⟨hw.1.aestronglyMeasurable,hw.2,fun t hmt => ?_⟩
  have ht := hsm.trans hmt
  have h₁ := (frozen_high_good hK hs hp L hi hr H hd ha hh ht hq hf b).1
  have h₂ := (frozen_high_good hK hs hp L hi hr H hd ha hh hmt hq hw b).1
  suffices h₁.toLp _ = h₂.toLp _ by
    exact h₁.coeFn_toLp.symm.trans ((congrArg (fun x : X Ω q => ⇑x) this).eventuallyEq.trans h₂.coeFn_toLp)
  apply VolterraTop.ext_of_observe hq₁
  intro g hg
  obtain ⟨_,_,hP⟩ := hp _ hqp.symm.lt
  obtain ⟨hm,hsol,_⟩ := hP a ha g hg
  have hpg : Good Ω (Real.conjExponent q) (P a g) := ⟨hm,hsol⟩
  have hlow := frozen_low hK hs hp L hi hr H ha (neg_lt_neg hmt)
    hqp.symm.lt (conj_le_two hq.le) hpg (!b) h
  have he := (hlow.2 (-s) (neg_lt_neg hsm) _ EventuallyEq.rfl).1
  rw [VolterraTop.observe_ae hq₁ hg h₁.coeFn_toLp, VolterraTop.observe_ae hq₁ hg h₂.coeFn_toLp,
    frozen_high_test hK hs hp L hi hr H hd ha hh ht hq hf b hg,
    frozen_high_test hK hs hp L hi hr H hd ha hh hmt hq hw b hg,
    frozen_high_test hK hs hp L hi hr H hd ha hh hsm hq hf b hlow.1.1]
  exact integral_congr_ae (he.mono fun y hy => congrArg (inner ℝ (f y)) hy)

theorem frozen_velocities (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) : Velocities K (frozen T) := by
  intro b q hq
  rcases le_or_gt q 2 with h|h
  · intro a ha d _ s m hsm f hf
    have hlow := frozen_low hK hs hp L hi hr H ha hsm hq h hf b d
    exact ⟨hlow.1.1.aestronglyMeasurable,hlow.1.2,
      fun t hmt => (hlow.2 t hmt _ EventuallyEq.rfl).2⟩
  · exact frozen_high hK hs hp L hi hr H hd b h

/-- All the high-side autonomous inputs from the low construction,
duality, and the qualitative stress outputs. -/
theorem highStokes_of_low (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hl : LowRep K T P)
    (H : LowLaws K T P) (hd : Duality K T P) (ho : StressOutputs K T) :
    VolterraTop.HighStokes K T P :=
  highStokes_of_frozen_velocity hK hs hp L hi hl H hd ho (frozen_velocities hK hs hp L hi hl H hd)

theorem composition_of_low (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hl : LowRep K T P) (H : LowLaws K T P)
    (hr : VolterraTop.HighRep K T P) (hd : Duality K T P) (ho : StressOutputs K T) :
    Composition K T :=
  composition hK hs hp L hi hl H (highStokes_of_low hK hs hp L hi hl H hd ho) hr hd ho

end Finn.VolterraRestart
