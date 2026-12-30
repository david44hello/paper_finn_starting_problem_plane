-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelColumn
public import Finn.DuhamelData
public import Finn.VolterraCompare
public import Finn.VolterraLow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelStressOrbit

open Window VolterraSpace VolterraBridge
open DuhamelColumn (freeStress)

/-! Recover the full matrix stress orbit from the two low-exponent
derivative orbits of projected tests. Frozen duality gives the same
observation at every pair of times with a given positive lag. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q p s t : ℝ} {F : Force} {g : Field}

private theorem zero_speed : MeasurableSpeed 0 :=
  ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩

/-- Membership must be proved before invoking duality on every test.
Use the finite stress estimate for the frozen family on this time window. -/
theorem stress_mem (S : VolterraTop.Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hq : 2 ≤ q) (hst : s < t) (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    MemLp (T.divergence a 0 t s F) (ENNReal.ofReal q) (dx (exterior K a)) := by
  have ht := sub_pos.mpr hst
  obtain ⟨_, _, hb⟩ := stress_finite_estimate S.gradient S.helmholtz S.duality S.composition
    ht hq le_rfl
  exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_two.trans_le hq))).mpr
    ((hb a ha 0 zero_speed s t ⟨ht, le_rfl⟩ F hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (matrix_memLp hf).eLpNorm_lt_top))

section Observations

variable [Fact (1 ≤ ENNReal.ofReal q)]

/-- Apply the separating-test criterion with counting measure in time.
Its only null set is empty, so strong measurability holds for the given
orbit itself. Whole-plane tests work for arbitrary restricted domains. -/
private theorem strong_of_observations (hq : 1 < q) {v : ℝ → X Ω q}
    (hm : ∀ g : Field, SmoothTest univ g →
      StronglyMeasurable (fun t => pairing Ω (v t) g)) :
    StronglyMeasurable v := by
  let : Fact (ENNReal.ofReal q ≠ ⊤) := ⟨ENNReal.ofReal_ne_top⟩
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have : SecondCountableTopology (X Ω q) := by unfold X dx; infer_instance
  let A (g : {g : Field // SmoothTest univ g}) := VolterraCompare.testMap Ω hq g.property
  have hsep : ∀ x y, (∀ g, A g x = A g y) → x = y := by
    intro x y h
    apply Lp.ext
    apply VolterraCompare.ae_of_tests
    intro g hg
    rw [← VolterraCompare.testMap_apply hq hg, ← VolterraCompare.testMap_apply hq hg]
    exact h ⟨g, hg⟩
  have hs : AEStronglyMeasurable v Measure.count := by
    refine Holder.strongly_of_tests A hsep fun g => ?_
    simpa only [A, VolterraCompare.testMap_apply] using
      (hm g g.property).measurable.aemeasurable (μ := Measure.count)
  obtain ⟨w, hw, he⟩ := hs
  rwa [funext (Measure.ae_count_iff.mp he)]

/-- Both matrix columns act by continuous functionals on the low Stokes
derivatives. The resulting scalar depends only on the time difference. -/
theorem observation (S : VolterraTop.Laws K T P) (L : LowStokes K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hq : 2 ≤ q) (hst : s < t)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : Real.HolderConjugate q p)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a)))
    {x : X (exterior K a) q} (hx : ⇑x =ᵐ[dx (exterior K a)] T.divergence a 0 t s F) :
    pairing (exterior K a) x g = ∑ i, DuhamelPair.atStress (exterior K a) hp F i
      (free K T a p true i (P a g) (t-s)) := by
  let := hp.ennrealOfReal
  have hp' : p ≤ 2 := by simpa only [hp.conjExponent_eq] using conj_le_two hq
  obtain ⟨_, _, hP⟩ := S.helmholtz p hp.symm.lt
  obtain ⟨hm, hs, _⟩ := hP a ha g hg
  have hi := Finn.Tested.integrable_inner ((Lp.memLp x).ae_eq hx) hg
  have hd := (S.duality a ha 0 zero_speed s t hst q hq q le_rfl g
    (by rwa [hp.conjExponent_eq])).2 _ hf hi
  refine Eq.trans (b := pairing (exterior K a) (T.divergence a 0 t s F) g)
    (integral_congr_ae (hx.mono fun _ h => by dsimp; rw [h])) ?_
  refine hd.trans (DuhamelPair.stress_value hp hf (v := T.forward a 0 t s (P a g)) ?_).symm
  intro i
  exact (free_ae S.stokes hp.symm.lt hp' ha ⟨hm, hs⟩ (sub_pos.mpr hst) true i).trans
    (L.lag a ha p hp.symm.lt hp' s t hst g g hg EventuallyEq.rfl true i)

end Observations

/-- Measurability for every matrix datum at every finite q ≥ 2, with the
prescribed extension by zero to nonpositive lags. -/
theorem orbits (S : VolterraTop.Laws K T P) (L : LowStokes K T P) :
    DuhamelColumn.Orbits K T := by
  intro a ha q hq _ F hf
  have hp := Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)
  let := exponent_fact hp.symm.lt
  refine strong_of_observations hp.lt fun g hg => ?_
  have hgm : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  obtain ⟨_, _, hP⟩ := S.helmholtz _ hp.symm.lt
  obtain ⟨hm, hs, _⟩ := hP a ha g hgm
  have hlow : StronglyMeasurable (fun t => ∑ i, DuhamelPair.atStress (exterior K a) hp F i
      (free K T a (Real.conjExponent q) true i (P a g) t)) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (DuhamelPair.atStress _ hp F i).continuous.comp_stronglyMeasurable
      (L.orbit a ha _ hp.symm.lt (conj_le_two hq) true i _ ⟨hm, hs⟩)
  convert hlow using 1
  funext t
  by_cases ht : 0 < t
  · have hx : ⇑(freeStress K T a q F t) =ᵐ[dx (exterior K a)] T.divergence a 0 t 0 F := by
      rw [freeStress, ite_eq_left ht]
      exact VolterraTop.pack_ae (stress_mem S ha hq ht hf)
    simpa only [sub_zero] using observation S L ha hq ht hp hf hgm hx
  · rw [← VolterraCompare.testMap_apply hp.lt hg, freeStress, ite_eq_right ht, map_zero]
    simp only [free, ite_eq_right ht, map_zero, Finset.sum_const_zero]

/-- The projected low-exponent lag law determines the entire stress at
positive time. Smooth whole-plane tests separate the two Lq outputs. -/
theorem lag (S : VolterraTop.Laws K T P) (L : LowStokes K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hq : 2 ≤ q) (hst : s < t)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    T.divergence a 0 t s F =ᵐ[dx (exterior K a)] T.divergence a 0 (t-s) 0 F := by
  have hp := Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)
  let := exponent_fact hp.lt
  let := exponent_fact hp.symm.lt
  have ht := sub_pos.mpr hst
  have hx := (stress_mem S ha hq hst hf).coeFn_toLp
  have hy := (stress_mem S ha hq ht hf).coeFn_toLp
  refine hx.symm.trans (EventuallyEq.trans ?_ hy)
  apply VolterraCompare.ae_of_tests
  intro g hg
  have hgm : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  rw [observation S L ha hq hst hp hf hgm hx, observation S L ha hq ht hp hf hgm hy, sub_zero]

/-- Supply all column inputs directly from the frozen laws and low Stokes
orbits. This construction also covers the self-dual exponent two. -/
theorem inputs (S : VolterraTop.Laws K T P) (L : LowStokes K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hq : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)] :
    DuhamelColumn.Inputs K T P a q :=
  ⟨ha, hq, S, orbits S L, fun _ _ hst _ hf => lag S L ha hq hst hf⟩

end Finn.DuhamelStressOrbit
