-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.EnergyVariationalSpace
public import Finn.EnergyVariationalTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.EnergyVariational

open EnergyTest

/-! The variational energy identity on a fixed domain. For almost every
time the velocity is a valid *spatial* graph test. Integrating its scalar
equation over a centered interval and then in the test time avoids choosing
a jointly measurable family of smooth approximations. -/

variable {Ω K : Set Plane} {r s : ℝ} {d : Speed} {u b c e : Flow} {F G : Stress}

/-- The correlation of the three variational loads with the velocity and
its two weak derivatives, all truncated to the observation interval. -/
def work (Ω : Set Plane) (s : ℝ) (b c e u : Flow) (G : Stress) (h : ℝ) : ℝ :=
  corr Ω s b u h + corr Ω s c (col G 0) h + corr Ω s e (col G 1) h

private theorem work_continuous (hu : MemLp (Function.uncurry u) 2 (cylinder Ω s))
    (hG : MemLp (Function.uncurry G) 2 (cylinder Ω s))
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω s))
    (hc : MemLp (Function.uncurry c) 2 (cylinder Ω s))
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω s)) :
    Continuous (work Ω s b c e u G) :=
  ((corr_continuous hb hu).add (corr_continuous hc (b := col G 0) (hG.eval 0))).add
    (corr_continuous he (b := col G 1) (hG.eval 1))

private theorem integrate_lags (hu : MemLp (Function.uncurry u) 2 (cylinder Ω s))
    (hG : MemLp (Function.uncurry G) 2 (cylinder Ω s))
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω s))
    (hc : MemLp (Function.uncurry c) 2 (cylinder Ω s))
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω s))
    (h : ℝ) (hh : 0 ≤ h)
    (hinc : ∀ᵐ t ∂volume.restrict (Ioo 0 s),
      centered Ω s u h t =
        (∫ x in Ioo (max 0 (t-h)) (min s (t+h)), pairing Ω (b x) (u t)) +
        (∫ x in Ioo (max 0 (t-h)) (min s (t+h)), pairing Ω (c x) (col G 0 t)) +
        ∫ x in Ioo (max 0 (t-h)) (min s (t+h)), pairing Ω (e x) (col G 1 t)) :
    (∫ t in Ioo 0 s, centered Ω s u h t) = ∫ z in Ioo (-h) h, work Ω s b c e u G z := by
  obtain ⟨ib,eb⟩ := corr_fubini hb hu h
  obtain ⟨ic,ec⟩ := corr_fubini hc (b := col G 0) (hG.eval 0) h
  obtain ⟨ie,ee⟩ := corr_fubini he (b := col G 1) (hG.eval 1) h
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable f (volume.restrict (Ioo (-h) h)) :=
    hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have jb := hi _ (corr_continuous hb hu)
  have jc := hi _ (corr_continuous hc (b := col G 0) (hG.eval 0))
  have je := hi _ (corr_continuous he (b := col G 1) (hG.eval 1))
  change (∫ t in Ioo 0 s, centered Ω s u h t) =
    ∫ z in Ioo (-h) h, (corr Ω s b u + corr Ω s c (col G 0) + corr Ω s e (col G 1)) z
  rw [integral_add' (jb.add jc) je, integral_add' jb jc, ← eb, ← ec, ← ee,
    ← integral_add' ib ic, ← integral_add' (ib.add ic) ie]
  apply integral_congr_ae
  filter_upwards [hinc] with t ht
  simp only [Pi.add_apply, clip_interval _ _ _ _ _ _ hh, ht]

private theorem cylinder_le (Ω : Set Plane) (hs : s ≤ r) :
    cylinder Ω s ≤ cylinder Ω r := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact Measure.prod_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo_right hs)) le_rfl

/-- The exact endpoint identity in terms of the variational loads. -/
theorem variational_identity (hdens : GraphDensity Ω) (hu : Admissible Ω r u G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω r))
    (hc : MemLp (Function.uncurry (load₀ d u F G)) 2 (cylinder Ω r))
    (he : MemLp (Function.uncurry (load₁ F G)) 2 (cylinder Ω r))
    (heq : Forced Ω r d u b F) (hs : 0 < s) (hsr : s ≤ r) :
    pairing Ω (u s) (u s) - pairing Ω (u 0) (u 0) =
      2 * work Ω s b (load₀ d u F G) (load₁ F G) u G 0 := by
  have hle := cylinder_le Ω hsr
  have hU := (DualMild.admissible_mem hu).mono_measure hle
  have hG := hu.grad.mono_measure hle
  have hB := hb.mono_measure hle
  have hC := hc.mono_measure hle
  have hE := he.mono_measure hle
  have hsub : Icc (0:ℝ) s ⊆ Icc 0 r := Icc_subset_Icc_right hsr
  refine centered_energy hs hU (fun x hx => (hu.weak _ (hu.mem (hsub hx))).mono hsub)
    (work_continuous hU hG hB hC hE) ?_
  intro h hh
  apply integrate_lags hU hG hB hC hE h hh
  have htr := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right hsr)) hu.trace
  filter_upwards [htr, ae_restrict_mem measurableSet_Ioo] with t hzt ht
  have ht' := hsub (Ioo_subset_Icc_self ht)
  have hst : max 0 (t-h) ≤ min s (t+h) :=
    le_trans (max_le ht.1.le (sub_le_self _ hh)) (le_min ht.2.le (le_add_of_nonneg_right hh))
  exact graph_increment hdens hu hb hc he heq hzt (hu.sol t ht')
    (le_max_left _ _) hst ((min_le_left _ _).trans hsr)



private theorem kinetic_pair {x : ℝ} (hx : MemLp (u x) 2 (dx Ω)) :
    (kinetic Ω u x).toReal = pairing Ω (u x) (u x) := by
  rw [kinetic_eq hx, pairing]
  simp_rw [real_inner_self_eq_norm_sq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private def dot (a b : Flow) : ℝ × Plane → ℝ := fun p => inner ℝ (a p.1 p.2) (b p.1 p.2)

private theorem dot_int {a : Flow} (ha : MemLp (Function.uncurry a) 2 (cylinder Ω s))
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω s)) :
    Integrable (dot a b) (cylinder Ω s) := inner_integrable ha hb

private theorem drift_integral (hu : MemLp (Function.uncurry u) 2 (cylinder Ω s))
    (hG : MemLp (Function.uncurry G) 2 (cylinder Ω s))
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 s), ZeroTrace Ω (u t) (G t))
    (hd : Measurable d) (hd' : ∀ t, |d t| ≤ 1) :
    let D := fun p : ℝ × Plane => d p.1 * dot u (col G 0) p
    Integrable D (cylinder Ω s) ∧ (∫ p, D p ∂cylinder Ω s) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  intro D
  have hi := dot_int hu (b := col G 0) (hG.eval 0)
  have hi' : Integrable D (cylinder Ω s) := by
    apply hi.norm.mono' ((hd.comp measurable_fst).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards with p
    rw [Pi.mul_apply, Function.comp_apply, norm_mul, Real.norm_eq_abs (d _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd' _)
  refine ⟨hi', ?_⟩
  rw [integral_prod _ hi']
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with t ht
  dsimp only [D]
  rw [integral_const_mul]
  exact mul_eq_zero_of_right _ (drift_zero ht 0)

/-- Identify the signed rate, with its integrability established separately
from the equality of its integral. -/
theorem rate_integral (hu : MemLp (Function.uncurry u) 2 (cylinder Ω s))
    (hG : MemLp (Function.uncurry G) 2 (cylinder Ω s))
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 s), ZeroTrace Ω (u t) (G t))
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω s))
    (hc : MemLp (Function.uncurry (load₀ d u F G)) 2 (cylinder Ω s))
    (he : MemLp (Function.uncurry (load₁ F G)) 2 (cylinder Ω s))
    (hd : Measurable d) (hd' : ∀ t, |d t| ≤ 1) :
    let R := fun p : ℝ × Plane => rate (u p.1 p.2) (b p.1 p.2) (F p.1 p.2) (G p.1 p.2)
    Integrable R (cylinder Ω s) ∧ (∫ p, R p ∂cylinder Ω s) =
      2 * work Ω s b (load₀ d u F G) (load₁ F G) u G 0 := by
  intro R
  let c := load₀ d u F G
  let e := load₁ F G
  let A := dot b u + dot c (col G 0) + dot e (col G 1)
  let D := fun p : ℝ × Plane => d p.1 * dot u (col G 0) p
  have hR : R = fun p => 2 * (A p - D p) := by
    funext p
    have hs : matrixSize (G p.1 p.2) ^ 2 = ∑ i, ‖G p.1 p.2 i‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    simp only [R, rate, hs, A, D, c, e, load₀, load₁, dot, col, Pi.add_apply,
      pair, Fin.sum_univ_two, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  obtain ⟨iD,eD⟩ := drift_integral hu hG hz hd hd'
  have h₀ : MemLp (Function.uncurry (col G 0)) 2 (cylinder Ω s) := hG.eval 0
  have h₁ : MemLp (Function.uncurry (col G 1)) 2 (cylinder Ω s) := hG.eval 1
  have ib := dot_int hb hu
  have ic := dot_int hc h₀
  have ie := dot_int he h₁
  have iA : Integrable A (cylinder Ω s) := (ib.add ic).add ie
  rw [hR]
  refine ⟨(iA.sub iD).const_mul 2, ?_⟩
  rw [integral_const_mul, integral_sub iA iD, eD, sub_zero, work, corr_zero hb hu,
    corr_zero hc h₀, corr_zero he h₁]
  unfold A
  rw [integral_add' (ib.add ic) ie, integral_add' ib ic]
  rfl



/-- The energy identity on one fixed domain, for every terminal time in
the closed interval. No regularity of the domain is used outside density. -/
theorem balance (hdens : GraphDensity Ω) (hd : Measurable d) (hd' : ∀ t, |d t| ≤ 1)
    (hu : Admissible Ω r u G) (hb : MemLp (Function.uncurry b) 2 (cylinder Ω r))
    (hF : MemLp (Function.uncurry F) 2 (cylinder Ω r)) (heq : Forced Ω r d u b F)
    (hs : s ∈ Icc 0 r) : Balance Ω u b F G s := by
  obtain ⟨hc,he⟩ := loads_mem hd hd' hu hF
  have hle := cylinder_le Ω hs.2
  have hz := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right hs.2)) hu.trace
  obtain ⟨hi,hr⟩ := rate_integral ((DualMild.admissible_mem hu).mono_measure hle)
    (hu.grad.mono_measure hle) hz (hb.mono_measure hle) (hc.mono_measure hle)
    (he.mono_measure hle) hd hd'
  refine ⟨hi, ?_⟩
  rcases hs.1.eq_or_lt with h | h
  · subst s
    simp [EnergyTest.cylinder]
  have h₀ : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, h.le.trans hs.2⟩
  rw [hr, kinetic_pair (hu.mem hs), kinetic_pair (hu.mem h₀), add_comm,
    ← sub_eq_iff_eq_add]
  exact variational_identity hdens hu hb hc he heq h hs.2

/-- Reduction of the common energy test to ordinary solenoidal graph
density, separately for each fixed exterior. No uniform estimate in the
body scale and no time-dependent approximation hypothesis are required. -/
theorem testing_of_graphDensity
    (hdens : ∀ a ∈ Ioc (0 : ℝ) (1/4), GraphDensity (exterior K a)) :
    EnergyTest.Testing K := by
  intro a ha r _ d hd hd' u b F G
  exact fun hu hb hF heq _ hs => balance (hdens a ha) hd hd' hu hb hF heq hs


end Finn.EnergyVariational
