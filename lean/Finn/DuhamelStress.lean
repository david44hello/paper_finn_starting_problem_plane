-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelColumn
public import Finn.VolterraCompare
public import Finn.VolterraSolve

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelStress

open Window VolterraTop VolterraSolve
open DuhamelColumn (freeStress)

/-! The stress equation in Section 2 has a singular free term. We use the
weighted Neumann series at every finite exponent q ≥ 2, including q = 2.
All spatial comparisons are made at each positive lag separately. -/

variable {K : Set Plane} {T : Evolution} {P : Projection}
  {a q r t s : ℝ} {d h : Speed} {F G : Force}
  [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]

private theorem stokes_pairing (H : Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hq : 2 ≤ q) (hst : s < t) (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    {x : X (exterior K a) q} (hx : ⇑x =ᵐ[dx (exterior K a)] T.divergence a 0 t s F)
    {g : Field} (hg : SmoothTest univ g) :
    pairing (exterior K a) x g =
      -(∫ y, pair (F y) (grad (T.forward a 0 t s (P a g)) y) ∂dx (exterior K a)) := by
  have hq' := one_lt_two.trans_le hq
  let := (Real.HolderConjugate.conjExponent hq').ennrealOfReal
  have hm : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  have hi := memLp_one_iff_integrable.mp
    ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 ((Lp.memLp x).ae_eq hx) hm)
  have h0 : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  rw [← observe_ae hq' hm (x := x) EventuallyEq.rfl, observe_ae hq' hm hx]
  exact (H.duality a ha 0 h0 s t hst q hq q le_rfl g hm).2 _ hf hi

/-- Frozen duality identifies the outputs even if the input stresses use
different spatial representatives at two incomparable exponents. -/
theorem stokes_congr (H : Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hq : 2 ≤ q) (hr : 2 ≤ r) (hst : s < t)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp G (ENNReal.ofReal r) (dx (exterior K a))) (he : F =ᵐ[dx (exterior K a)] G)
    {x : X (exterior K a) q} {y : X (exterior K a) r}
    (hx : ⇑x =ᵐ[dx (exterior K a)] T.divergence a 0 t s F)
    (hy : ⇑y =ᵐ[dx (exterior K a)] T.divergence a 0 t s G) :
    ⇑x =ᵐ[dx (exterior K a)] ⇑y := by
  apply VolterraCompare.ae_of_tests
  intro φ hφ
  rw [stokes_pairing H ha hq hst hf hx hφ, stokes_pairing H ha hr hst hg hy hφ]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

variable (D : DuhamelColumn.Inputs K T P a q) (E : DuhamelColumn.Inputs K T P a r)

/-- No compatibility of the chosen representatives of Lq classes is assumed. -/
theorem op_ae_of_ae (hst : s < t) {x : X (exterior K a) q} {f : Field}
    (he : ⇑x =ᵐ[dx (exterior K a)] f) :
    ⇑(D.op t s x) =ᵐ[dx (exterior K a)] T.divergence a 0 t s (column f) := by
  have hf := (column_size _ _ _ ((Lp.memLp x).ae_eq he)).1
  have hm := D.stress_mem hst hf
  refine (stokes_congr D.laws D.scale D.high D.high hst
    (column_size _ _ _ (Lp.memLp x)).1 hf ?_ (D.op_ae hst x) hm.coeFn_toLp).trans hm.coeFn_toLp
  filter_upwards [he] with z hz
  simp only [column, hz]

theorem kernel_congr (d : Speed) (hst : s < t)
    {x : X (exterior K a) q} {y : X (exterior K a) r}
    (he : ⇑x =ᵐ[dx (exterior K a)] ⇑y) :
    ⇑(D.kernel d t s x) =ᵐ[dx (exterior K a)] ⇑(E.kernel d t s y) :=
  VolterraCompare.smul_ae (d s) ((op_ae_of_ae D hst he).trans (E.op_ae hst y).symm)

abbrev Solves (d : Speed) (F : Force) (v : ℝ → X (exterior K a) q) :=
  Solution (D.kernel d) (freeStress K T a q F) v

def solution (d : Speed) (F : Force) : ℝ → X (exterior K a) q :=
  series (D.kernel d) (freeStress K T a q F)

/-- The weighted equation, convergence at every positive time, and
integrability of each successive convolution in the expansion. -/
theorem solution_spec (hd : VolterraSpace.Drift d)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    Solves D d F (solution D d F) ∧ ∀ t : ℝ, 0 < t →
      HasSum (fun n => term (D.kernel d) (freeStress K T a q F) n t) (solution D d F t) ∧
      ∀ n, IntegrableOn (fun u => D.kernel d t u
        (term (D.kernel d) (freeStress K T a q F) n u)) (Ioo 0 t) := by
  obtain ⟨_, _, hc, hb, hk, h0⟩ := D.bounds hd hf
  have hm := D.orbits a D.scale q D.high F hf
  have hA := D.action hd
  exact ⟨series_solution hc hb hA hk hm h0, fun _ ht =>
    ⟨(term_summable hc hb hA hk hm h0 ht).hasSum,
      fun n => term_integrable hc hb hA hk hm h0 n ht⟩⟩

theorem eq_solution (hd : VolterraSpace.Drift d)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    {v : ℝ → X (exterior K a) q} (hv : Solves D d F v) :
    EqOn v (solution D d F) (Ioi 0) := by
  obtain ⟨_, _, hc, _, hk, _⟩ := D.bounds hd hf
  exact hv.unique (solution_spec D hd hf).1 hc hk

theorem term_congr (hd : VolterraSpace.Drift d)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp G (ENNReal.ofReal r) (dx (exterior K a))) (he : F =ᵐ[dx (exterior K a)] G)
    (n : ℕ) (ht : 0 < t) :
    ⇑(term (D.kernel d) (freeStress K T a q F) n t) =ᵐ[dx (exterior K a)]
      ⇑(term (E.kernel d) (freeStress K T a r G) n t) := by
  refine VolterraCompare.term_ae (one_lt_two.trans_le D.high) (one_lt_two.trans_le E.high)
    (fun _ hτ => stokes_congr D.laws D.scale D.high E.high hτ hf hg he
      (D.free_ae hτ hf) (E.free_ae hτ hg))
    (fun _ _ hu _ _ hx => kernel_congr D E d hu.2 hx)
    (fun τ hτ => ((solution_spec D hd hf).2 τ hτ).2)
    (fun τ hτ => ((solution_spec E hd hg).2 τ hτ).2) n ht

theorem solution_congr (hd : VolterraSpace.Drift d)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp G (ENNReal.ofReal r) (dx (exterior K a))) (he : F =ᵐ[dx (exterior K a)] G)
    (ht : 0 < t) :
    ⇑(solution D d F t) =ᵐ[dx (exterior K a)] ⇑(solution E d G t) :=
  VolterraCompare.hasSum_ae (one_lt_two.trans_le D.high) (one_lt_two.trans_le E.high)
    ((solution_spec D hd hf).2 t ht).1 ((solution_spec E hd hg).2 t ht).1
    (fun n => term_congr D E hd hf hg he n ht)

/-- The exponents need not be ordered. Either or both may equal two. -/
theorem high_high (hd : VolterraSpace.Drift d)
    (hfq : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hfr : MemLp F (ENNReal.ofReal r) (dx (exterior K a))) (ht : 0 < t) :
    ⇑(solution D d F t) =ᵐ[dx (exterior K a)] ⇑(solution E d F t) :=
  solution_congr D E hd hfq hfr EventuallyEq.rfl ht

section Tests

variable {v : ℝ → X (exterior K a) q} {V : Flow}

/-- Applying an Lq dual observation gives the field equation with any
choice of representative at each positive time. -/
theorem test (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) (hv : Solves D d F v)
    (he : ∀ u : ℝ, 0 < u → ⇑(v u) =ᵐ[dx (exterior K a)] V u) (ht : 0 < t)
    {g : Field} (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    let Ω := exterior K a
    let B := fun u => d u * pairing Ω (T.divergence a 0 t u (column (V u))) g
    IntegrableOn B (Ioo 0 t) ∧
      pairing Ω (V t) g = pairing Ω (T.divergence a 0 t 0 F) g + ∫ u in Ioo 0 t, B u := by
  have hq := one_lt_two.trans_le D.high
  let L := observe hq hg
  have h : (fun u => L (D.kernel d t u (v u))) =ᵐ[volume.restrict (Ioo 0 t)]
      fun u => d u * pairing (exterior K a) (T.divergence a 0 t u (column (V u))) g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [D.kernel_apply, map_smul, smul_eq_mul]
    exact congrArg (d u * ·) (observe_ae hq hg (op_ae_of_ae D hu.2 (he u hu.1)))
  have hi := hv.integrable t ht
  refine ⟨(L.integrable_comp hi).congr h, ?_⟩
  have hsol := congrArg L (hv.eqn t ht)
  rw [map_add, ← L.integral_comp_comm hi, integral_congr_ae h] at hsol
  rw [← observe_ae hq hg (he t ht), ← observe_ae hq hg (D.free_ae ht hf)]
  exact hsol

/-- Gradient tests on the whole plane encode the zero normal trace as well
as the divergence constraint. Each term on the right is a Stokes output. -/
theorem good (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) (hv : Solves D d F v)
    (he : ∀ u : ℝ, 0 < u → ⇑(v u) =ᵐ[dx (exterior K a)] V u) (ht : 0 < t) :
    Good (exterior K a) q (V t) := by
  have hm (u : ℝ) (hu : 0 < u) := (Lp.memLp (v u)).ae_eq (he u hu)
  refine ⟨hm t ht, ?_⟩
  intro φ hφ
  let z : Field := fun y => WithLp.toLp 2 (fun i => Dx i φ y)
  have hz : MemLp z (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) := by
    apply memLp_piLp_iff.mpr
    intro i
    have h : Continuous (Dx i φ) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (h.memLp_of_hasCompactSupport (μ := volume) (hφ.2.1.fderiv_apply ℝ (axis i))).restrict _
  have hp (w : Field) : pairing (exterior K a) w z =
      ∫ y, ∑ i, w y i * Dx i φ y ∂dx (exterior K a) := by
    simp [pairing, z, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [← hp, (test D hf hv he ht hz).2, hp, D.stress_sol ht hf φ hφ, zero_add]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hs := D.stress_sol hu.2 (column_size _ _ _ (hm u hu.1)).1
  rw [hp, hs φ hφ, mul_zero, Pi.zero_apply]

end Tests

theorem solution_zero (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) (ht : 0 < t) :
    solution D 0 F t = freeStress K T a q F t := by
  have hd : VolterraSpace.Drift 0 := ⟨measurable_const, fun _ => by simp⟩
  rw [(solution_spec D hd hf).1.eqn t ht]
  simp only [D.kernel_apply, Pi.zero_apply, zero_smul, integral_zero, add_zero]

/-- A candidate is obtained from one admissible exponent. -/
inductive Value (K : Set Plane) (T : Evolution) (P : Projection) (a : ℝ)
    (d : Speed) (F : Force) (t : ℝ) : Field → Prop where
  | mk {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (D : DuhamelColumn.Inputs K T P a q)
      (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
      Value K T P a d F t (solution D d F t)

theorem Value.agree {v w : Field} (hv : Value K T P a d F t v) (hw : Value K T P a d F t w)
    (hd : VolterraSpace.Drift d) (ht : 0 < t) : v =ᵐ[dx (exterior K a)] w := by
  cases hv with
  | mk D hf =>
    cases hw with
    | mk E hg => exact high_high D E hd hf hg ht

theorem Value.measurable {w : Field} (hw : Value K T P a d F t w) : StronglyMeasurable w := by
  cases hw with
  | mk D hf => exact Lp.stronglyMeasurable _

open Classical in
/-- One stress action for all exponents. At zero speed keep the original
Stokes representative, including on the diagonal and outside the Lq classes. -/
def stress (K : Set Plane) (T : Evolution) (P : Projection) (a : ℝ)
    (h : Speed) (t s : ℝ) (F : Force) : Field :=
  if h = 0 then T.divergence a 0 t s F else
  if hv : ∃ w, Value K T P a (fun u => -h (s+u)) F (t-s) w then hv.choose else 0

theorem stress_zero (K : Set Plane) (T : Evolution) (P : Projection) (a : ℝ) :
    stress K T P a 0 = T.divergence a 0 := by
  funext t s F
  simp [stress]

/-- Away from zero speed the chosen spatial representative itself is
measurable. At zero speed we retain the supplied representative. -/
theorem stress_spatial (K : Set Plane) (T : Evolution) (P : Projection) (a : ℝ)
    (hh : h ≠ 0) (t s : ℝ) (F : Force) : StronglyMeasurable (stress K T P a h t s F) := by
  rw [stress, ite_eq_right hh]
  split
  · rename_i hv
    exact hv.choose_spec.measurable
  · exact stronglyMeasurable_const

/-- Agreement holds at every strictly positive elapsed time, also at zero
speed where stationarity is used only as an a.e. identity. -/
theorem stress_ae (hh : MeasurableSpeed h) (hst : s < t)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    stress K T P a h t s F =ᵐ[dx (exterior K a)] ⇑(solution D (fun u => -h (s+u)) F (t-s)) := by
  have ht := sub_pos.mpr hst
  by_cases h0 : h = 0
  · subst h
    have hz : (fun u => -(0 : Speed) (s+u)) = (0 : Speed) := by ext; simp
    rw [stress_zero, hz, solution_zero D hf ht]
    exact (D.lag s t hst F hf).trans (D.free_ae ht hf).symm
  · have hv : ∃ w, Value K T P a (fun u => -h (s+u)) F (t-s) w := ⟨_, .mk D hf⟩
    rw [stress, ite_eq_right h0, dite_eq_left hv]
    exact hv.choose_spec.agree (.mk D hf) (VolterraSpace.signed_drift hh false s) ht

theorem stress_lag (hh : MeasurableSpeed h) (s : ℝ)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) (t : ℝ) (ht : 0 < t) :
    ⇑(solution D (fun u => -h (s+u)) F t) =ᵐ[dx (exterior K a)] stress K T P a h (s+t) s F := by
  simpa only [add_sub_cancel_left] using
    (stress_ae D hh (lt_add_of_pos_right s ht) hf).symm

include D in
/-- The selected field satisfies the Duhamel formula against every dual
Lq test, with time measured from s and the forward drift sign. -/
theorem stress_tested (hh : MeasurableSpeed h) (s : ℝ) (ht : 0 < t)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    let V := fun u => stress K T P a h (s+u) s F
    Window.Tested (exterior K a) (ENNReal.ofReal (Real.conjExponent q)) t (V t)
      (T.divergence a 0 t 0 F) (fun u => -h (s+u))
      (fun u => T.divergence a 0 t u (column (V u))) := by
  have hd : VolterraSpace.Drift (fun u => -h (s+u)) := VolterraSpace.signed_drift hh false s
  exact fun _ hg _ => test D hf (solution_spec D hd hf).1
    (V := fun u => stress K T P a h (s+u) s F) (stress_lag D hh s hf) ht hg

include D in
theorem stress_good (hh : MeasurableSpeed h) (hst : s < t)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    Good (exterior K a) q (stress K T P a h t s F) := by
  have hd : VolterraSpace.Drift (fun u => -h (s+u)) := VolterraSpace.signed_drift hh false s
  simpa only [add_sub_cancel] using good D hf (solution_spec D hd hf).1
    (V := fun u => stress K T P a h (s+u) s F) (stress_lag D hh s hf) (sub_pos.mpr hst)

include D in
theorem stress_outputs (hh : MeasurableSpeed h) (hst : s < t)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    AEStronglyMeasurable (stress K T P a h t s F) (dx (exterior K a)) ∧
      Solenoidal (exterior K a) (stress K T P a h t s F) := by
  have hgood := stress_good D hh hst hf
  exact ⟨hgood.1.aestronglyMeasurable, hgood.2⟩

include D E in
/-- The selector respects the spatial quotient on the input side too. -/
theorem stress_congr (hh : MeasurableSpeed h) (hst : s < t)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp G (ENNReal.ofReal r) (dx (exterior K a))) (he : F =ᵐ[dx (exterior K a)] G) :
    stress K T P a h t s F =ᵐ[dx (exterior K a)] stress K T P a h t s G :=
  (stress_ae D hh hst hf).trans
    ((solution_congr D E (VolterraSpace.signed_drift hh false s) hf hg he (sub_pos.mpr hst)).trans
      (stress_ae E hh hst hg).symm)

theorem stress_toLp (hh : MeasurableSpeed h) (hst : s < t)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    (stress_good D hh hst hf).1.toLp (stress K T P a h t s F) =
      solution D (fun u => -h (s+u)) F (t-s) :=
  Lp.ext ((stress_good D hh hst hf).1.coeFn_toLp.trans (stress_ae D hh hst hf))

include D in
/-- Strong measurability in elapsed time in Lq after extension by zero. -/
theorem stress_measurable (hh : MeasurableSpeed h) (s : ℝ)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    StronglyMeasurable (fun t : ℝ => if 0 < t then
      pack (exterior K a) q (stress K T P a h (s+t) s F) else 0) := by
  have hd : VolterraSpace.Drift (fun u => -h (s+u)) := VolterraSpace.signed_drift hh false s
  convert (solution_spec D hd hf).1.meas.indicator (measurableSet_Ioi (a := (0:ℝ))) using 1
  funext t
  by_cases ht : 0 < t
  · rw [ite_eq_left ht, indicator_of_mem (mem_Ioi.mpr ht)]
    exact Lp.ext ((pack_ae (stress_good D hh (lt_add_of_pos_right s ht) hf).1).trans
      (stress_lag D hh s hf t ht).symm)
  · rw [ite_eq_right ht, indicator_of_notMem (mt mem_Ioi.mp ht)]

section Bounds

variable {k : ℝ}

/-- A single coefficient works for all scales, drifts and data. The
preliminary weighted bound in the solution class may depend on all three. -/
theorem solution_bound (H : Laws K T P) (hq : 2 ≤ q) (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ} (D : DuhamelColumn.Inputs K T P a q) {d : Speed},
      VolterraSpace.Drift d → ∀ {F : Force}, MemLp F (ENNReal.ofReal q) (dx (exterior K a)) →
      ∀ {v}, Solves D d F v → ∀ t ∈ Ioc 0 k, ‖v t‖ₑ ≤
        ENNReal.ofReal (L * t ^ (-(1/2:ℝ))) * tensorNorm (exterior K a) F (ENNReal.ofReal q) := by
  obtain ⟨C, hc, hC⟩ := stress_finite_estimate H.gradient H.helmholtz H.duality
    H.composition hk hq le_rfl
  obtain ⟨L, hl, hL⟩ := Window.volterra hk hc
  refine ⟨L, hl, ?_⟩
  intro a D d hd F hf v hv
  have h0 : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have hS {s t : ℝ} (ht : t-s ∈ Ioc 0 k) (G : Force)
      (hg : MemLp G (ENNReal.ofReal q) (dx (exterior K a))) :
      eLpNorm (T.divergence a 0 t s G) (ENNReal.ofReal q) (dx (exterior K a)) ≤
        ENNReal.ofReal (C * (t-s) ^ (-(1/2:ℝ))) * tensorNorm (exterior K a) G (ENNReal.ofReal q) := by
    have hdiag : decay (t-s) q (ENNReal.ofReal q) (1/2) = (t-s) ^ (-(1/2:ℝ)) := by
      simp [decay, ENNReal.toReal_ofReal (zero_le_two.trans hq)]
    simpa only [Window.stress, frozen, hdiag] using hC a D.scale 0 h0 s t ht G hg
  refine hL (tensorNorm (exterior K a) F (ENNReal.ofReal q)) (matrix_memLp hf).eLpNorm_lt_top
    (fun t => ‖v t‖ₑ) ?_ ?_
  · obtain ⟨M, _, hM⟩ := hv.bound k hk
    refine ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun t ht => ?_⟩
    have := ht.1
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hM t ht)
  · intro t ht
    rw [hv.eqn t ht.1]
    refine (eNorm_add_le _ _).trans
      (add_le_add ?_ ((eNorm_integral_le_lintegral_eNorm _).trans ?_))
    · rw [Lp.eNorm_def, eLpNorm_congr_ae (D.free_ae ht.1 hf)]
      simpa only [sub_zero] using hS (s := 0) (t := t) (by rwa [sub_zero]) F hf
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have htu : t-u ∈ Ioc 0 k := ⟨sub_pos.mpr hu.2, (sub_le_self t hu.1.le).trans ht.2⟩
      have := htu.1
      rw [← ofReal_norm, ← ofReal_norm, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
        ← ENNReal.ofReal_mul (by positivity), D.kernel_apply, norm_smul]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_of_le_one_left (norm_nonneg _) (hd.2 u)).trans
        (D.column_estimate hc hu.2 (hS htu) (v u))

/-- The diagonal stress estimate of the bounded-time lemma. -/
theorem stress_bound (H : Laws K T P) (hq : 2 ≤ q) (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ}, DuhamelColumn.Inputs K T P a q →
      ∀ {h : Speed}, MeasurableSpeed h → ∀ {s t : ℝ}, t-s ∈ Ioc 0 k →
      ∀ {F : Force}, MemLp F (ENNReal.ofReal q) (dx (exterior K a)) →
      eLpNorm (stress K T P a h t s F) (ENNReal.ofReal q) (dx (exterior K a)) ≤
        ENNReal.ofReal (L * (t-s) ^ (-(1/2:ℝ))) * tensorNorm (exterior K a) F (ENNReal.ofReal q) := by
  obtain ⟨L, hl, hL⟩ := solution_bound H hq hk
  refine ⟨L, hl, ?_⟩
  intro a D h hh s t ht F hf
  have hd : VolterraSpace.Drift (fun u => -h (s+u)) := VolterraSpace.signed_drift hh false s
  rw [eLpNorm_congr_ae (stress_ae D hh (sub_pos.mp ht.1) hf), ← Lp.eNorm_def]
  exact hL D hd hf (solution_spec D hd hf).1 _ ht

end Bounds

end Finn.DuhamelStress
