-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.FixedConstruction
public import Finn.StokesColumnProofDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesColumnProof

open Window VolterraBridge VolterraSpace
open VolterraTop (frozen Laws)
open VolterraSolenoidal (StokesParts)

/-! The first-column compatibility used in Lemma 2 follows from the
zero-speed laws. In particular the compact graph approximation is a
consequence of the ordinary L² boundary law on the fixed test orbit.
No Volterra solution or compatibility assumption is used. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a s t q r : ℝ} {u w f g : Field}

private theorem zero_speed : MeasurableSpeed 0 :=
  ⟨measurable_const, fun _ => ⟨le_rfl,zero_le_one⟩⟩

private theorem swap (Ω : Set Plane) (f g : Field) : pairing Ω f g = pairing Ω g f :=
  integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

private theorem smooth_mem (hg : SmoothTest univ g) (p : ℝ≥0∞) :
    MemLp g p (dx Ω) :=
  (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict Ω

private theorem conj_ge_two (hq : 1 < q) (hq' : q ≤ 2) : 2 ≤ Real.conjExponent q := by
  simpa only [Real.HolderConjugate.two_two.conjExponent_eq] using conj_anti hq hq'

private theorem projected_good (hp : Helmholtz K P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hq : 1 < q) (hg : MemLp g (ENNReal.ofReal q) (dx (exterior K a))) :
    Good (exterior K a) q (P a g) := by
  obtain ⟨_,_,h⟩ := hp q hq
  obtain ⟨hm,hs,_⟩ := h a ha g hg
  exact ⟨hm,hs⟩

private theorem low_two (H : Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hst : s < t) (hq : 1 < q) (hq' : q ≤ 2) (hf : Good (exterior K a) q f) :
    Good (exterior K a) 2 (T.forward a 0 t s f) := by
  obtain ⟨_,_,h⟩ := H.stokes.1 false q hq 2 hq' le_rfl
  exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr zero_lt_two)).mpr
    ((h a ha s t hst f hf.1 hf.2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top)),
    (H.composition.1 false q hq a ha 0 zero_speed s t hst f hf).2.1⟩

private theorem high_mem (H : Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hst : s < t) (hr : 2 ≤ r) (hf : Good (exterior K a) r f) :
    MemLp (T.forward a 0 t s f) (ENNReal.ofReal r) (dx (exterior K a)) := by
  rcases hr.eq_or_lt with rfl | h
  · exact (low_two H ha hst one_lt_two le_rfl hf).1
  obtain ⟨_,_,hb⟩ := H.diagonal h
  exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_two.trans h))).mpr
    (((hb a ha s t hst f hf.1).1 hf.2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top))

private theorem two_dual (H : Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hst : s < t) (hr : 2 ≤ r) (hf : Good (exterior K a) 2 f)
    (hm : MemLp (T.forward a 0 t s f) (ENNReal.ofReal r) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent r)) (dx (exterior K a))) :
    pairing (exterior K a) (T.forward a 0 t s f) g =
      pairing (exterior K a) f (T.forward a 0 t s (P a g)) := by
  let := (Real.HolderConjugate.conjExponent (one_lt_two.trans_le hr)).ennrealOfReal
  have hi := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hm hg)
  have h := (H.duality a ha 0 zero_speed s t hst 2 le_rfl r hr g hg).1 false f hf hi
  simpa only [flow, Bool.false_eq_true, ↓reduceIte, Bool.not_false, neg_neg, frozen] using h

/-- Projected symmetry for low data. Split at an interior time so the
first forward step is in L². Duality on the second step produces the
first adjoint step. Reverse composition then gives the full test orbit.
The Helmholtz projections enter through the two frozen dualities. -/
theorem projected_pairing (H : Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hst : s < t) (hq : 1 < q) (hq' : q ≤ 2)
    (hw : MemLp w (ENNReal.ofReal q) (dx (exterior K a))) (hg : SmoothTest univ g) :
    pairing (exterior K a) (T.forward a 0 t s (P a w)) g =
      pairing (exterior K a) w (T.forward a 0 t s (P a g)) := by
  obtain ⟨m,hsm,hmt⟩ := exists_between hst
  have hqp := Real.HolderConjugate.conjExponent hq
  have h2 := conj_ge_two hq hq'
  have hpw := projected_good H.helmholtz ha hq hw
  have hpg := projected_good H.helmholtz ha one_lt_two (smooth_mem hg _)
  have hx := low_two H ha hsm hq hq' hpw
  have hy := low_two H ha hmt one_lt_two le_rfl hpg
  have hf : T.forward a 0 t s (P a w) =ᵐ[dx (exterior K a)]
      T.forward a 0 t m (T.forward a 0 m s (P a w)) :=
    (H.composition.1 false q hq a ha 0 zero_speed s m hsm _ hpw).2.2 t hmt
  have hb : T.forward a 0 t s (P a g) =ᵐ[dx (exterior K a)]
      T.forward a 0 m s (T.forward a 0 t m (P a g)) := by
    have h := (H.composition.1 true 2 one_lt_two a ha 0 zero_speed (-t) (-m)
      (neg_lt_neg hmt) _ hpg).2.2 (-s) (neg_lt_neg hsm)
    simpa only [velocity, flow, frozen, ↓reduceIte, neg_neg] using h
  have hz := high_mem H ha hst h2
    (projected_good H.helmholtz ha hqp.symm.lt (smooth_mem hg _))
  have hw' : MemLp w (ENNReal.ofReal (Real.conjExponent (Real.conjExponent q)))
      (dx (exterior K a)) := by rwa [hqp.symm.conjExponent_eq]
  rw [congr_left hf, two_dual H ha hmt le_rfl hx (low_two H ha hmt one_lt_two le_rfl hx).1
    (smooth_mem hg _), swap, ← two_dual H ha hsm h2 hy (hz.ae_eq hb) hw',
    ← congr_left hb, swap]

private theorem column_mem (H : Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hst : s < t) (hr : 2 ≤ r) (hu : MemLp u (ENNReal.ofReal r) (dx (exterior K a))) :
    MemLp (T.divergence a 0 t s (column u)) (ENNReal.ofReal r) (dx (exterior K a)) := by
  have ht := sub_pos.mpr hst
  obtain ⟨_,_,hb⟩ := stress_finite_estimate H.gradient H.helmholtz H.duality H.composition
    ht hr le_rfl
  obtain ⟨hc,he⟩ := column_size _ _ _ hu
  have h := hb a ha 0 zero_speed s t ⟨ht,le_rfl⟩ _ hc
  simp only [stress, frozen, he] at h
  exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_two.trans_le hr))).mpr
    (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top))

/-- Only the zero-speed test orbit at positive lag is approximated.
The tests may meet the body since the weak derivative uses zero extensions. -/
def OrbitApprox (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ t > 0, ∀ g : Field, SmoothTest univ g →
    ∀ q : ℝ, 1 < q → q ≤ 2 → ∀ r : ℝ, 2 ≤ r →
    let Ω := exterior K a
    let v := T.forward a 0 t 0 (P a g)
    ∃ z : ℕ → Field, (∀ n, SmoothTest univ (z n)) ∧
      Tendsto (fun n => eLpNorm (z n - v) (ENNReal.ofReal (Real.conjExponent q)) (dx Ω))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Dx 0 (z n) - Dx 0 v)
        (ENNReal.ofReal (Real.conjExponent r)) (dx Ω)) atTop (𝓝 0)

private theorem orbit_mem (H : Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (ht : 0 < t) (hg : SmoothTest univ g) (hq : 1 < q) (hq' : q ≤ 2) (hr : 2 ≤ r) :
    let Ω := exterior K a
    let v := T.forward a 0 t 0 (P a g)
    MemLp v (ENNReal.ofReal (Real.conjExponent q)) (dx Ω) ∧
      MemLp v (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) ∧
      MemLp (Dx 0 v) (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) := by
  have hqp := (Real.HolderConjugate.conjExponent hq).symm.lt
  have hrp := (Real.HolderConjugate.conjExponent (one_lt_two.trans_le hr)).symm.lt
  have hlow := component_mem H.stokes hrp (conj_le_two hr) ha
    (projected_good H.helmholtz ha hrp (smooth_mem hg _)) ht
  exact ⟨high_mem H ha ht (conj_ge_two hq hq')
    (projected_good H.helmholtz ha hqp (smooth_mem hg _)), hlow false 0, hlow true 0⟩

/-- A single zero-extension law at exponent 2 suffices. The low
Stokes velocity estimate provides the extra integrability at the
conjugate of r needed by the cutoff in the graph density argument. -/
theorem orbitApprox (H : Laws K T P)
    (hparts : ∀ a ∈ Ioc (0:ℝ) (1/4), StokesParts K T a 2 0) : OrbitApprox K T P := by
  intro a ha t ht g hg q hq hq' r hr
  obtain ⟨hf,hv,hD⟩ := orbit_mem H ha ht hg hq hq' hr
  have hq₁ := (Real.HolderConjugate.conjExponent hq).symm.lt
  have hr₁ := (Real.HolderConjugate.conjExponent (one_lt_two.trans_le hr)).symm.lt
  exact graph_density_on (exponent_fact hq₁).out ENNReal.ofReal_ne_top
    (exponent_fact hr₁).out ENNReal.ofReal_ne_top hf hv hD
    (hparts a ha t ht _ (projected_good H.helmholtz ha one_lt_two (smooth_mem hg _)))

private theorem pairing_limit (hq : 1 < q)
    (hw : MemLp w (ENNReal.ofReal q) (dx Ω))
    (hf : MemLp f (ENNReal.ofReal (Real.conjExponent q)) (dx Ω))
    {z : ℕ → Field} (hz : ∀ n, SmoothTest univ (z n))
    (hl : Tendsto (fun n => eLpNorm (z n - f) (ENNReal.ofReal (Real.conjExponent q)) (dx Ω))
      atTop (𝓝 0)) :
    Tendsto (fun n => pairing Ω w (z n)) atTop (𝓝 (pairing Ω w f)) := by
  have hp := (Real.HolderConjugate.conjExponent hq).symm
  let := exponent_fact hp.lt
  have hw' : MemLp w (ENNReal.ofReal (Real.conjExponent (Real.conjExponent q))) (dx Ω) := by
    rwa [hp.conjExponent_eq]
  have hm (n : ℕ) : MemLp (z n) (ENNReal.ofReal (Real.conjExponent q)) (dx Ω) :=
    smooth_mem (hz n) _
  have h := (VolterraTop.observe hp.lt hw').continuous.continuousAt.tendsto.comp
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' z hm f hf).mpr hl)
  rw [VolterraTop.observe_ae hp.lt hw' hf.coeFn_toLp, swap] at h
  exact h.congr fun n => (VolterraTop.observe_ae hp.lt hw' (hm n).coeFn_toLp).trans (swap _ _ _)

/-- Transfer the weak derivative to a projected Stokes test by two
independent Hölder limits. All orbit memberships follow from (ds)
and the frozen high-exponent estimate. -/
theorem orbit_parts (H : Laws K T P) (A : OrbitApprox K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < t) (hg : SmoothTest univ g)
    (hq : 1 < q) (hq' : q ≤ 2) (hr : 2 ≤ r)
    (hu : MemLp u (ENNReal.ofReal r) (dx (exterior K a)))
    (hw : MemLp w (ENNReal.ofReal q) (dx (exterior K a)))
    (hd : ∀ z, SmoothTest univ z → pairing (exterior K a) w z =
      -pairing (exterior K a) u (Dx 0 z)) :
    pairing (exterior K a) w (T.forward a 0 t 0 (P a g)) =
      -pairing (exterior K a) u (Dx 0 (T.forward a 0 t 0 (P a g))) := by
  obtain ⟨hv,_,hD⟩ := orbit_mem H ha ht hg hq hq' hr
  obtain ⟨z,hz,hl,hD'⟩ := A a ha t ht g hg q hq hq' r hr
  have hwz := pairing_limit hq hw hv hz hl
  have huz := pairing_limit (one_lt_two.trans_le hr) hu hD
    (fun n => EnergyTest.smooth_dx (hz n) 0) hD'
  exact tendsto_nhds_unique (hwz.congr fun n => hd _ (hz n)) huz.neg

/-- Time invariance is needed only for a derivative of a projected
compact test. It holds by definition for the raw fixed-domain data. -/
def TestLag (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ s t : ℝ, s < t → ∀ g, SmoothTest univ g →
    Dx 0 (T.forward a 0 (t-s) 0 (P a g)) =ᵐ[dx (exterior K a)]
      Dx 0 (T.forward a 0 t s (P a g))

/-- The required column identity for all mixed exponents, including
both endpoints at 2. -/
theorem stokesColumn_of_approx (H : Laws K T P) (L : TestLag K T P)
    (A : OrbitApprox K T P) : StokesColumn K T P := by
  intro a ha q hq hq' r hr s t hst u w Ω hu hw hd
  have ht := sub_pos.mpr hst
  have hv : MemLp (T.forward a 0 (t-s) 0 (P a w)) (ENNReal.ofReal q) (dx Ω) :=
    component_mem H.stokes hq hq' ha (projected_good H.helmholtz ha hq hw) ht false 0
  have hj := column_mem H ha hst hr hu
  have hr₁ := one_lt_two.trans_le hr
  let := exponent_fact hq
  let := exponent_fact hr₁
  refine hv.coeFn_toLp.symm.trans (EventuallyEq.trans (VolterraCompare.ae_of_tests
    (x := hv.toLp _) (y := hj.toLp _) ?_) hj.coeFn_toLp)
  intro g hg
  rw [congr_left hv.coeFn_toLp, congr_left hj.coeFn_toLp, projected_pairing H ha ht hq hq' hw hg,
    orbit_parts H A ha ht hg hq hq' hr hu hw hd]
  have hrp := Real.HolderConjugate.conjExponent hr₁
  have hg' : MemLp g (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) := smooth_mem hg _
  let := hrp.ennrealOfReal
  have hi := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hj hg')
  have he := (H.duality a ha 0 zero_speed s t hst r hr r le_rfl g hg').2 _
    (column_size _ _ _ hu).1 hi
  have hcol : pairing Ω (T.divergence a 0 t s (column u)) g =
      -pairing Ω u (Dx 0 (T.forward a 0 t s (P a g))) := by
    simpa [frozen, pair, column, grad, Fin.sum_univ_two, pairing] using he
  have hlag := L a ha s t hst g hg
  rw [hcol]
  exact congrArg Neg.neg (integral_congr_ae (hlag.mono fun y hy => congrArg (inner ℝ (u y)) hy))

/-- Discharge the column field of VolterraSelect.Compatible from
the frozen laws and the two other fields, using only L² parts. -/
theorem stokesColumn (H : Laws K T P) (L : LowStokes K T P)
    (hparts : ∀ a ∈ Ioc (0:ℝ) (1/4), StokesParts K T a 2 0) : StokesColumn K T P := by
  refine stokesColumn_of_approx H ?_ (orbitApprox H hparts)
  intro a ha s t hst g hg
  exact L.lag a ha 2 one_lt_two le_rfl s t hst g g (smooth_mem hg _) EventuallyEq.rfl true 0

theorem compatible (H : Laws K T P) (L : LowStokes K T P)
    (hparts : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ q : ℝ, 1 < q → q ≤ 2 → StokesParts K T a q 0) :
    VolterraSelect.Compatible K T P :=
  ⟨L,stokesColumn H L (fun a ha => hparts a ha 2 one_lt_two le_rfl),hparts⟩

/-- On the scaled one-body maps no separate lag law is needed. -/
theorem raw_column (D : FixedDomain.Data) (H : Laws K D.raw D.projection)
    (hparts : ∀ a ∈ Ioc (0:ℝ) (1/4), StokesParts K D.raw a 2 0) :
    StokesColumn K D.raw D.projection := by
  refine stokesColumn_of_approx H ?_ (orbitApprox H hparts)
  intro a _ s t _ g _
  simp [FixedDomain.Data.raw]

end Finn.StokesColumnProof
