-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TestedTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Tested

open Finn.Weak

/-! ## Testing and subtracting (9) and (10) in Lemma 6

The terminal velocity is extended by zero. At the earlier time we extend
z by zero and then remove the whole-plane lift. No evolution identity on
the obstacle, or comparison of the two adjoints, is assumed. -/

variable {K : Set Plane} {T : Evolution} {P : Trajectory} {f g E : Field}
  {s t k : ℝ}

/-- Equation (10) tested against a solenoidal field on the whole plane.
This assumption involves neither the body K nor the exterior evolution T.
The existence of the time integrals is proved in `TestedTime`. -/
def FreeLift (E : Field) : Prop :=
  ∀ P : Trajectory, P.Admissible → P.lam ∈ Icc (0 : ℝ) 1 →
    ∀ s t : ℝ, s < t → ∀ g : Field, test g →
    dot ((P.lam * P.h t) • E) g =
      dot ((P.lam * P.h s) • E) (freeAdjoint P.h t (t-s) g) +
      (∫ r in Ioo s t, dot (source P E r) (freeAdjoint P.h t (t-r) g)) +
      ∫ r in Ioo s t, dot (P.lam • E) (freeAdjoint P.h t (t-r) g) ∂P.h.measure

/-- The past term after the two initial conditions have been subtracted.
The L⁴ datum propagated by T is solenoidal by the solution hypothesis. -/
theorem past_split (hK : Body K) (hE : Lift E) (hw : Window K T) (hd : Duality K T)
    (hp : P.Solution K T E) (ht : t ∈ P.I) (hg : SmoothTest (exterior K P.a) g)
    (hdiv : ∀ y, divV g y = 0) (hk : 0 < k) :
    pairing (exterior K P.a) (T.forward P.a P.h t (t-k) (P.z E (t-k))) g -
      dot ((P.lam * P.h (t-k)) • E) (freeAdjoint P.h t k g) =
    past K E P t g k + dot ((exterior K P.a).indicator (P.z E (t-k))) (diff K T P t g k) := by
  have hs := earlier hp.2.2.1 ht (sub_lt_self t hk)
  have hh := speed hp.2.2.1
  have hm := measurable_exterior hK P.a
  have hz := z_memLp hE hp hs
  have hzi := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hz
  have hL := (lift_memLp (p := 4) hE).const_smul (P.lam * P.h (t-k))
  have hext := adjoint_mem (p := 4/3) hK hw (by norm_num [ENNReal.toReal_div])
    (by finiteness) hp.1 hh hk hg hdiv t
  have hq : (1 : ℝ≥0∞) ≤ 4/3 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hfree := Adjoint.memLp_freeAdjoint hg.1.continuous hg.2.1 P.h t
    hk.le hq (by finiteness)
  have := conjugate
  rw [hd.forward _ hp.1 _ hh _ _ (sub_lt_self t hk) _ hg hdiv _ hz
      (hp.2.2.2.2.2.1 _ hs),
    past, filled, diff,
    dot_sub_left (integrable_inner hzi hfree) (integrable_inner hL hfree),
    dot_sub_right (integrable_inner hzi hext) (integrable_inner hzi hfree),
    adjointExt, dot_indicator_right hm, pairing_indicator hm]
  ring

/-- Test the projected part of (9) at a single positive time lag.
The first assertion justifies splitting its spatial integral off the force. -/
theorem projected_test (hK : Body K) (hd : Duality K T) (hp : P.Solution K T E)
    (hg : SmoothTest (exterior K P.a) g) (hdiv : ∀ y, divV g y = 0) (hst : s < t)
    (hf : MemLp f 2 volume) :
    MemLp (T.projected P.a P.h t s f) 2 (dx (exterior K P.a)) ∧
    pairing (exterior K P.a) (T.projected P.a P.h t s f) g =
      dot f (adjointExt K T P.a P.h t (t-s) g) := by
  rw [adjointExt, sub_sub_cancel, dot_indicator_right (measurable_exterior hK P.a)]
  exact hd.projected _ hp.1 _ (speed hp.2.2.1) _ _ hst _ hg hdiv f (hf.restrict _)

theorem dot_diff (hK : Body K) (hw : Window K T) (hp : P.Solution K T E)
    (hg : SmoothTest (exterior K P.a) g) (hdiv : ∀ y, divV g y = 0) (hst : s < t)
    (hf : MemLp f 2 volume) :
    dot f (diff K T P t g (t-s)) =
      dot f (adjointExt K T P.a P.h t (t-s) g) - dot f (freeAdjoint P.h t (t-s) g) := by
  have hext := adjoint_mem (p := 2) hK hw (by norm_num) (by finiteness) hp.1
    (speed hp.2.2.1) (sub_pos.mpr hst) hg hdiv t
  have hfree := Adjoint.memLp_freeAdjoint (p := 2) hg.1.continuous hg.2.1 P.h t
    (sub_nonneg.mpr hst.le) (by norm_num) (by finiteness)
  exact dot_sub_right (integrable_inner hf hext) (integrable_inner hf hfree)

/-- Lebesgue integrand of (9), before separating the two spatial pairings. -/
def combined (K : Set Plane) (T : Evolution) (E : Field) (P : Trajectory)
    (t : ℝ) (g : Field) (r : ℝ) : ℝ :=
  pairing (exterior K P.a) (T.divergence P.a P.h t r (P.F r) +
    T.projected P.a P.h t r (source P E r)) g

/-- Stieltjes integrand of (9). -/
def acceleration (K : Set Plane) (T : Evolution) (E : Field) (P : Trajectory)
    (t : ℝ) (g : Field) (r : ℝ) : ℝ :=
  pairing (exterior K P.a) (T.projected P.a P.h t r (P.lam • E)) g

/-- Separate the Lebesgue source from the stress before subtracting (10).
The given integrability of the combined term and the adjoint bound imply
the integrability of the force pairing on its own. -/
theorem split_volume (hK : Body K) (hE : Lift E) (hw : Window K T) (hd : Duality K T)
    (hm : AdjointMeasurable K T) (hp : P.Solution K T E) (ht : t ∈ P.I)
    (hg : test g) (hsup : tsupport g ⊆ exterior K P.a) (hk : 0 < k)
    (hi : IntegrableOn (combined K T E P t g) (Ioo (t-k) t)) :
    IntegrableOn (fun r => pairing (exterior K P.a)
      (T.divergence P.a P.h t r (P.F r)) g) (Ioo (t-k) t) ∧
    IntegrableOn (fun r => dot (source P E r) (diff K T P t g (t-r))) (Ioo (t-k) t) ∧
    (∫ r in Ioo (t-k) t, combined K T E P t g r) -
      (∫ r in Ioo (t-k) t, dot (source P E r) (freeAdjoint P.h t (t-r) g)) =
    forceTerm K T P t g k +
      ∫ r in Ioo (t-k) t, dot (source P E r) (diff K T P t g (t-r)) := by
  have hg' : SmoothTest (exterior K P.a) g := ⟨hg.1.1, hg.1.2.1, hsup⟩
  have hgm := (Geometry.datum_of_smoothTest hg' hg.2).1
  have hh := speed hp.2.2.1
  have hext := (adjoint_samples hK hw hm hp.1 hh (sub_lt_self t hk) hg' hg.2).integrable_source
    hE hp.2.2.1
  have hfree := (free_samples hh hg (t-k) t volume).integrable_source hE hp.2.2.1
  let μ := volume.restrict (Ioo (t-k) t)
  let F := fun r => pairing (exterior K P.a) (T.divergence P.a P.h t r (P.F r)) g
  let A := fun r => dot (source P E r) (adjointExt K T P.a P.h t (t-r) g)
  let B := fun r => dot (source P E r) (freeAdjoint P.h t (t-r) g)
  let D := fun r => dot (source P E r) (diff K T P t g (t-r))
  change Integrable A μ at hext
  change Integrable B μ at hfree
  have hsplit : combined K T E P t g =ᵐ[μ] F + A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, stress_memLp_ae hp ht (t-k)]
      with r hr hF
    have hdiv := divergence_mem hw hp.1 hh hr.2 hF
    obtain ⟨hproj, hpair⟩ := projected_test hK hd hp hg' hg.2 hr.2 (source_memLp hE P r)
    rw [combined, pairing_add (integrable_inner hdiv hgm) (integrable_inner hproj hgm), hpair]
    rfl
  have hforce : Integrable F μ := by
    refine (Integrable.sub hi hext).congr ?_
    filter_upwards [hsplit] with r hr
    rw [Pi.sub_apply, hr, Pi.add_apply, add_sub_cancel_right]
  have herr : D =ᵐ[μ] A - B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact dot_diff hK hw hp hg' hg.2 hr.2 (source_memLp hE P r)
  refine ⟨hforce, (hext.sub hfree).congr herr.symm, ?_⟩
  change (∫ r, combined K T E P t g r ∂μ) - (∫ r, B r ∂μ) =
    (∫ r, F r ∂μ) + ∫ r, D r ∂μ
  rw [integral_congr_ae hsplit, integral_congr_ae herr,
    integral_add' hforce hext, integral_sub' hext hfree, add_sub_assoc]

/-- The Stieltjes measure is kept throughout. Only the open interval is
used, so the adjoint need not satisfy any stated diagonal convention. -/
theorem split_stieltjes (hK : Body K) (hE : Lift E) (hw : Window K T) (hd : Duality K T)
    (hp : P.Solution K T E) (hg : test g) (hsup : tsupport g ⊆ exterior K P.a)
    (hi : IntegrableOn (acceleration K T E P t g) (Ioo s t) P.h.measure) :
    IntegrableOn (fun r => dot (P.lam • E) (diff K T P t g (t-r))) (Ioo s t) P.h.measure ∧
    (∫ r in Ioo s t, acceleration K T E P t g r ∂P.h.measure) -
      (∫ r in Ioo s t, dot (P.lam • E) (freeAdjoint P.h t (t-r) g) ∂P.h.measure) =
    ∫ r in Ioo s t, dot (P.lam • E) (diff K T P t g (t-r)) ∂P.h.measure := by
  have hg' : SmoothTest (exterior K P.a) g := ⟨hg.1.1, hg.1.2.1, hsup⟩
  have hf := (lift_memLp (p := 2) hE).const_smul P.lam
  have hfree := integrable_free_stieltjes hE hp.2.2.1 hg s t
  have heq : (fun r => acceleration K T E P t g r -
      dot (P.lam • E) (freeAdjoint P.h t (t-r) g)) =ᵐ[P.h.measure.restrict (Ioo s t)]
      (fun r => dot (P.lam • E) (diff K T P t g (t-r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [acceleration, (projected_test hK hd hp hg' hg.2 hr.2 hf).2,
      dot_diff hK hw hp hg' hg.2 hr.2 hf]
  exact ⟨(Integrable.sub hi hfree).congr heq,
    (integral_sub hi hfree).symm.trans (integral_congr_ae heq)⟩

/-- The three time integrals in the conclusion, for the measures appearing
in the definitions of `forceTerm` and `defect`. -/
structure IntegrableTerms (K : Set Plane) (T : Evolution) (E : Field) (P : Trajectory)
    (t : ℝ) (g : Field) (k : ℝ) : Prop where
  force : IntegrableOn (fun r => pairing (exterior K P.a)
    (T.divergence P.a P.h t r (P.F r)) g) (Ioo (t-k) t)
  source : IntegrableOn (fun r => dot (Weak.source P E r) (diff K T P t g (t-r)))
    (Ioo (t-k) t)
  stieltjes : IntegrableOn (fun r => dot (P.lam • E) (diff K T P t g (t-r)))
    (Ioo (t-k) t) P.h.measure

/-- The direct subtraction, valid at every positive lag. In particular all
three signed time integrals in the conclusion are well defined. -/
theorem tested_at (hK : Body K) (hE : Lift E) (hw : Window K T) (hd : Duality K T)
    (hm : AdjointMeasurable K T) (hfree : FreeLift E) (hp : P.Solution K T E)
    (ht : t ∈ P.I) (hg : test g) (hsup : tsupport g ⊆ exterior K P.a) (hk : 0 < k) :
    IntegrableTerms K T E P t g k ∧
    dot ((exterior K P.a).indicator (P.v t)) g =
      past K E P t g k + forceTerm K T P t g k + defect K T E P t g k := by
  have hg' : SmoothTest (exterior K P.a) g := ⟨hg.1.1, hg.1.2.1, hsup⟩
  have hst := sub_lt_self t hk
  have hs := earlier hp.2.2.1 ht hst
  obtain ⟨hi, hj, heq⟩ := hp.2.2.2.2.2.2.2.2 _ hs t ht hst g hg'
  change pairing (exterior K P.a) (P.z E t) g =
    pairing (exterior K P.a) (T.forward P.a P.h t (t-k) (P.z E (t-k))) g +
      (∫ r in Ioo (t-k) t, combined K T E P t g r) +
      ∫ r in Ioo (t-k) t, acceleration K T E P t g r ∂P.h.measure at heq
  have hzero := hfree P hp.2.2.1 hp.2.1 (t-k) t hst g hg
  rw [sub_sub_cancel] at hzero
  have hfinal := final_pairing hK hE hp ht hg'
  have hinitial := past_split hK hE hw hd hp ht hg' hg.2 hk
  obtain ⟨hforce, hsource, hvol⟩ := split_volume hK hE hw hd hm hp ht hg hsup hk hi
  obtain ⟨hacc, hdh⟩ := split_stieltjes (s := t-k) (t := t) hK hE hw hd hp hg hsup hj
  refine ⟨⟨hforce, hsource, hacc⟩, ?_⟩
  unfold defect
  linear_combination heq - hzero - hfinal + hinitial + hvol + hdh

/-- Lemma 6, the exact tested identity from (9), the whole-plane lift (10),
Lemma 2 and the indicated linear properties of the exterior family. -/
theorem testedIdentity (hK : Body K) (hE : Lift E) (hw : Window K T) (hd : Duality K T)
    (hm : AdjointMeasurable K T) (hfree : FreeLift E) : Weak.TestedIdentity K T E := by
  intro P hp t ht g hg hsup k hk
  exact (tested_at hK hE hw hd hm hfree hp ht hg hsup (zero_lt_one.trans_le hk)).2

/-- Use the same two-direction duality and projection bound as Lemma 2.
The extra projection laws only identify the operators on representatives. -/
theorem testedIdentity_of_window {Q : Window.Projection} (hK : Body K) (hE : Lift E)
    (hw : Window K T) (hQ : Window.Helmholtz K Q) (hd : Window.Duality K T Q)
    (hc : ProjectionLaws K T Q) (hm : AdjointMeasurable K T) (hfree : FreeLift E) :
    Weak.TestedIdentity K T E :=
  testedIdentity hK hE hw (duality_of_window hw hQ hd hc) hm hfree

end Finn.Tested
