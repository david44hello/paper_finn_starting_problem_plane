-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Continuation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation

/-! Glue an increasing sequence of solutions by extending each by zero.
Uniqueness makes the extensions eventually constant almost everywhere.
On each finite slab their norms have a common bound even if the sequence
stops short of the right endpoint. -/

namespace Global

variable {Ω : Set Plane} {s t : ℝ} {x y v : Flow} {R : Flow → Flow}

abbrev ambient (Ω : Set Plane) := (volume : Measure ℝ).prod (dx Ω)

abbrev window (t : ℝ) := Ioo 0 t ×ˢ (univ : Set Plane)

theorem window_meas (t : ℝ) : MeasurableSet (window t) :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem slab_eq (Ω : Set Plane) (t : ℝ) :
    slab Ω 0 t = (ambient Ω).restrict (window t) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact Measure.restrict_prod_eq_prod_univ _

theorem eqTo_iff : EqTo Ω t x y ↔
    ∀ᵐ z ∂ambient Ω, z ∈ window t → x z.1 z.2 = y z.1 z.2 := by
  rw [EqTo, EventuallyEq, slab_eq, ae_restrict_iff' (window_meas t)]
  rfl

theorem shorter (hst : s ≤ t) (hx : Prefix Ω R t x) : Prefix Ω R s x := by
  refine ⟨hx.1, eqTo_iff.mpr ?_⟩
  filter_upwards [eqTo_iff.mp hx.2] with z hz
  exact fun p => hz ⟨⟨p.1.1, p.1.2.trans_le hst⟩, p.2⟩

theorem at_zero : EqTo Ω 0 x y := by
  simp [EqTo, slab, EventuallyEq]

/-- Apply the estimate starting at zero. The last factor vanishes on
the whole slab on which the two inputs agree. -/
theorem causal (hc : Control Ω v R) (ht : 0 < t) (hx : Loc Ω x) (hy : Loc Ω y)
    (he : EqTo Ω t x y) : EqTo Ω t (R x) (R y) := by
  obtain ⟨C, _, h⟩ := hc
  have hn : N Ω 0 t (x - y) = 0 := by
    rw [N, eLpNorm_eq_zero_iff (by norm_num)]
    exact he.mono fun _ e => sub_eq_zero.mpr e
  have hle := h 0 t le_rfl ht x y hx hy at_zero
  rw [hn, mul_zero, nonpos_iff_eq_zero, N, eLpNorm_eq_zero_iff (by norm_num)] at hle
  exact hle.mono fun _ e => sub_eq_zero.mp e

def cut (t : ℝ) (x : Flow) := (window t).indicator (Function.uncurry x)

theorem cut_norm (Ω : Set Plane) (t b : ℝ) (x : Flow) :
    eLpNorm (cut t x) 4 (slab Ω 0 b) = N Ω 0 (min t b) x := by
  rw [cut, eLpNorm_indicator_eq_eLpNorm_restrict (window_meas t).nullMeasurableSet,
    N, slab_eq, slab_eq, Measure.restrict_restrict (window_meas t)]
  simp only [window, prod_inter_prod, Ioo_inter_Ioo, sup_idem, inter_self]

/-- A common bound on every truncated solution passes to its a.e. limit. -/
theorem loc_limit (hb : Bounded Ω R) {u : ℕ → ℝ} {f : ℕ → Flow}
    (hu : ∀ n, 0 < u n) (hf : ∀ n, Prefix Ω R (u n) (f n))
    (hl : ∀ᵐ z ∂ambient Ω, Tendsto (fun n => cut (u n) (f n) z) atTop (𝓝 (x z.1 z.2))) :
    Loc Ω x := by
  intro b hpos
  obtain ⟨M, hM, hbound⟩ := hb b hpos
  have hnorm (n : ℕ) : eLpNorm (cut (u n) (f n)) 4 (slab Ω 0 b) ≤ M := by
    rw [cut_norm]
    exact hbound _ ⟨lt_min (hu n) hpos, min_le_right _ _⟩ _ (shorter (min_le_left _ _) (hf n))
  have hm (n : ℕ) : AEStronglyMeasurable (cut (u n) (f n)) (slab Ω 0 b) :=
    aestronglyMeasurable_of_eLpNorm_ne_top ((hnorm n).trans_lt hM).ne
  have hl' : ∀ᵐ z ∂slab Ω 0 b, Tendsto (fun n => cut (u n) (f n) z) atTop
      (𝓝 (Function.uncurry x z)) := by
    rw [slab_eq]
    exact ae_restrict_of_ae hl
  have hx := aestronglyMeasurable_of_tendsto_ae atTop hm hl'
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  exact (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hnorm) hm hx hl').trans_lt hM

/-- On the nth window the entire tail agrees a.e. with the nth solution.
Take the countable intersection before forming the pointwise limit. -/
theorem stabilize (huniq : Unique Ω R) {u : ℕ → ℝ} {f : ℕ → Flow}
    (hmono : Monotone u) (hu : ∀ n, 0 < u n) (hf : ∀ n, Prefix Ω R (u n) (f n)) :
    ∀ᵐ z ∂ambient Ω, ∀ n, z ∈ window (u n) →
      Tendsto (fun m => cut (u m) (f m) z) atTop (𝓝 (f n z.1 z.2)) := by
  refine ae_all_iff.mpr fun n => ?_
  have hall : ∀ᵐ z ∂ambient Ω, ∀ m, n ≤ m → z ∈ window (u n) →
      f n z.1 z.2 = f m z.1 z.2 := by
    refine ae_all_iff.mpr fun m => ?_
    by_cases h : n ≤ m
    · have he := huniq _ (hu n) _ _ (hf n) (shorter (hmono h) (hf m))
      exact (eqTo_iff.mp he).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hall] with z hz
  intro hzn
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hnm
  have hzm : z ∈ window (u m) := ⟨⟨hzn.1.1, hzn.1.2.trans_le (hmono hnm)⟩, hzn.2⟩
  rw [cut, indicator_of_mem hzm]
  exact hz m hnm hzn

theorem glue (hc : Control Ω v R) (hb : Bounded Ω R) (huniq : Unique Ω R)
    {u : ℕ → ℝ} (hmono : Monotone u) (hu : ∀ n, 0 < u n)
    (hsol : ∀ n, ∃ f, Prefix Ω R (u n) f) :
    ∃ x, Loc Ω x ∧ ∀ n, EqTo Ω (u n) x (R x) := by
  choose f hf using hsol
  let x : Flow := fun r y => limUnder atTop (fun n => cut (u n) (f n) (r, y))
  have hs := stabilize huniq hmono hu hf
  have hx : Loc Ω x := by
    apply loc_limit hb hu hf
    filter_upwards [hs] with z hz
    apply tendsto_nhds_limUnder
    by_cases h : ∃ n, z ∈ window (u n)
    · obtain ⟨n, hn⟩ := h
      exact ⟨_, hz n hn⟩
    · refine ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)⟩
      exact (indicator_of_notMem (fun hn => h ⟨n, hn⟩) _).symm
  refine ⟨x, hx, fun n => ?_⟩
  have he : EqTo Ω (u n) x (f n) := by
    apply eqTo_iff.mpr
    filter_upwards [hs] with z hz
    exact fun hn => (hz n hn).limUnder_eq
  have hr := causal hc (hu n) hx (hf n).1 he
  exact he.trans ((hf n).2.trans hr.symm)

/-- The windows are open at the right endpoint, so a cofinal sequence
already gives equality on the limiting slab. -/
theorem cover {u : ℕ → ℝ} (hu : ∀ r < t, ∃ n, r < u n)
    (he : ∀ n, EqTo Ω (u n) x y) : EqTo Ω t x y := by
  have hall : ∀ᵐ z ∂ambient Ω, ∀ n, z ∈ window (u n) → x z.1 z.2 = y z.1 z.2 :=
    ae_all_iff.mpr fun n => eqTo_iff.mp (he n)
  apply eqTo_iff.mpr
  filter_upwards [hall] with z hz
  intro ht
  obtain ⟨n, hn⟩ := hu z.1 ht.1.2
  exact hz n ⟨⟨ht.1.1, hn⟩, ht.2⟩

/-- A finite upper bound on solvable times would yield a solution up
to their supremum, which can itself be extended. -/
theorem solve_finite (hc : Control Ω v R) (hv : Loc Ω v) (hb : Bounded Ω R)
    (huniq : Unique Ω R) (hext : Extend Ω R) (b : ℝ) :
    ∃ x, Prefix Ω R b x := by
  let S := {t : ℝ | 0 < t ∧ ∃ x, Prefix Ω R t x}
  obtain ⟨a, ha, hsol⟩ := hext 0 le_rfl v ⟨hv, at_zero⟩
  have haS : a ∈ S := ⟨ha, hsol⟩
  by_contra h
  have hbd : BddAbove S := by
    refine ⟨b, ?_⟩
    rintro t ⟨_, x, hx⟩
    exact le_of_not_gt fun hbt => h ⟨x, shorter hbt.le hx⟩
  have hpos := ha.trans_le (le_csSup hbd haS)
  obtain ⟨u, hmono, hlim, hu⟩ := exists_seq_tendsto_sSup ⟨a, haS⟩ hbd
  obtain ⟨x, hx, hfix⟩ := glue hc hb huniq hmono (fun n => (hu n).1) (fun n => (hu n).2)
  have hend : EqTo Ω (sSup S) x (R x) :=
    cover (fun _ hr => (hlim.eventually (lt_mem_nhds hr)).exists) hfix
  obtain ⟨t, ht, hnew⟩ := hext _ hpos.le x ⟨hx, hend⟩
  exact ht.not_ge (le_csSup hbd (show t ∈ S from ⟨hpos.trans ht, hnew⟩))

end Global

/-- Global continuation of the local fixed points in space-time L⁴.
Choose the response to the glued flow as the representative. -/
theorem global_fixed {Ω : Set Plane} {v : Flow} {R : Flow → Flow}
    (hc : Control Ω v R) (hv : Loc Ω v) (hR : ∀ x, Loc Ω x → Loc Ω (R x))
    (hb : Bounded Ω R) (huniq : Unique Ω R) (hext : Extend Ω R) :
    ∃ x, Loc Ω x ∧ ∀ t > 0, EqTo Ω t x (R x) := by
  let u : ℕ → ℝ := fun n => n + 1
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have hmono : Monotone u := fun _ _ h => add_le_add_left (Nat.cast_le.mpr h) _
  obtain ⟨x, hx, hfix⟩ := Global.glue hc hb huniq hmono hu
    (fun n => Global.solve_finite hc hv hb huniq hext (u n))
  refine ⟨R x, hR x hx, fun t ht => Global.causal hc ht hx (hR x hx) ?_⟩
  refine Global.cover (fun r _ => ?_) hfix
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact ⟨n, hn.trans_le (le_add_of_nonneg_right zero_le_one)⟩

end Finn.Continuation
