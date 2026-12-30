-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.RestartNorm

/-! Smooth-test duality for an L² time slice, including L∞ as a possible
output. We adapt the compact truncation argument of Finn.SmoothingTest
to the L² pairing provided by weak continuity. -/

variable {Ω S : Set Plane} {f g v : Field} {C p q : ℝ≥0∞}

/-- Hölder's inequality for the spatial pairing, also at the endpoint. -/
theorem pairing_le [q.HolderConjugate p] (Ω : Set Plane) (f g : Field) :
    ‖pairing Ω f g‖ₑ ≤ eLpNorm f q (dx Ω) * eLpNorm g p (dx Ω) := by
  unfold pairing
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_eNorm_le_eLpNorm_one.trans ?_)
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
    (f := f) (g := g) (μ := dx Ω) (p := q) (q := p)
    (inner ℝ) 1 (continuous_fst.inner continuous_snd)
    (ae_of_all _ fun _ => by simpa using norm_inner_le_norm (𝕜 := ℝ) _ _)
    (zero_lt_one : (0 : ℝ≥0∞) < 1)
  simpa using h

/-- Compact support inside Ω permits approximation in both dual norms. -/
private theorem approximate (ho : IsOpen Ω) (hs : IsCompact S) (hsub : S ⊆ Ω)
    (hf : MemLp f 2 (dx Ω)) (hfs : Function.support f ⊆ S)
    (hp : 1 ≤ p) (hp' : p ≤ 2) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ ε : ℝ, 0 < ε → ∃ g : Field, SmoothTest Ω g ∧
      eLpNorm (f - g) 2 (dx Ω) ≤ ENNReal.ofReal ε ∧
      eLpNorm (f - g) p (dx Ω) ≤ ENNReal.ofReal ε * D := by
  obtain ⟨L,hL,hSL,hLΩ⟩ := exists_compact_between hs ho hsub
  obtain ⟨χ,hχ,hχ01,hχs,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hs.isClosed hSL
  have hχL : tsupport χ ⊆ L := by
    rw [tsupport, hχs]
    exact closure_minimal interior_subset hL.isClosed
  let μ := (dx Ω).restrict L
  have hμ : μ univ < ⊤ := by
    rw [show μ = (dx Ω).restrict L from rfl, Measure.restrict_apply_univ]
    exact (Measure.restrict_le_self L).trans_lt hL.measure_lt_top
  have h₂ : (2 : ℝ≥0∞) < ⊤ := by finiteness
  have hp0 := zero_lt_one.trans_le hp
  have he : 0 ≤ 1/p.toReal - 1/(2 : ℝ≥0∞).toReal :=
    sub_nonneg.mpr (one_div_le_one_div_of_le
      (ENNReal.toReal_pos hp0.ne' (hp'.trans_lt h₂).ne) (ENNReal.toReal_mono h₂.ne hp'))
  refine ⟨μ univ ^ (1/p.toReal - 1/(2 : ℝ≥0∞).toReal),
    ENNReal.rpow_lt_top_of_nonneg he hμ.ne, ?_⟩
  intro ε hε
  have : IsFiniteMeasureOnCompacts (dx Ω) := by unfold dx; infer_instance
  obtain ⟨u,hu,hu',hfu⟩ := hf.exist_eLpNorm_sub_le h₂.ne (hp.trans hp') hε
  let g := χ • u
  have hg : SmoothTest Ω g := ⟨hχ.smul hu', hu.smul_left,
    (tsupport_smul_subset_left χ u).trans (hχL.trans hLΩ)⟩
  have heq : f - g = χ • (f - u) := by
    funext y
    by_cases h : f y = 0
    · simp [h, g]
    · simp [g, (hχ1 y).mp (hfs h)]
  have hfg : eLpNorm (f - g) 2 (dx Ω) ≤ ENNReal.ofReal ε := by
    refine le_trans (eLpNorm_mono_ae
      (hf.aestronglyMeasurable.sub hg.1.continuous.aestronglyMeasurable) ?_) hfu
    apply ae_of_all
    intro y
    have hy := hχ01 (mem_range_self y)
    change ‖(f - g) y‖ ≤ _
    rw [heq, Pi.smul_apply', norm_smul, Real.norm_of_nonneg hy.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hy.2
  refine ⟨g, hg, hfg, ?_⟩
  have hl : L.indicator (f - g) = f - g := by
    rw [heq, indicator_eq_self]
    exact (Function.support_smul_subset_left _ _).trans ((subset_tsupport χ).trans hχL)
  conv_lhs => rw [← hl, eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet.nullMeasurableSet]
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp' hp0).trans
    (mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hfg) _)

/-- A test supported on a compact subset, still only in L². -/
private theorem compact_test (ho : IsOpen Ω) (hv : MemLp v 2 (dx Ω)) (hC : C < ⊤)
    (hp : 1 ≤ p) (hp' : p ≤ 2)
    (htest : ∀ g : Field, SmoothTest Ω g → ‖pairing Ω v g‖ₑ ≤ C * eLpNorm g p (dx Ω))
    (hs : IsCompact S) (hsub : S ⊆ Ω) (hf : MemLp f 2 (dx Ω))
    (hfs : Function.support f ⊆ S) :
    ‖pairing Ω v f‖ₑ ≤ C * eLpNorm f p (dx Ω) := by
  obtain ⟨D,hD,ha⟩ := approximate ho hs hsub hf hfs hp hp'
  have hε : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))))
  have hlim := (ENNReal.Tendsto.const_mul hε (Or.inr hv.eLpNorm_lt_top.ne)).add
    (ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x := eLpNorm f p (dx Ω))).add
      (ENNReal.Tendsto.mul_const hε (Or.inr hD.ne))) (Or.inr hC.ne))
  simp only [mul_zero, zero_mul, add_zero, zero_add] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hpos
  obtain ⟨g,hg,hfg,hfg'⟩ := ha ε hpos
  have hg₂ : MemLp g 2 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict Ω
  have heq : pairing Ω v f = pairing Ω v (f - g) + pairing Ω v g := by
    unfold pairing
    simp only [Pi.sub_apply, inner_sub_right]
    rw [integral_sub (Tested.integrable_inner hv hf) (Tested.integrable_inner hv hg₂),
      sub_add_cancel]
  rw [heq]
  refine (eNorm_add_le _ _).trans (add_le_add
    ((pairing_le (q := 2) (p := 2) Ω v (f - g)).trans (mul_le_mul_right hfg _))
    ((htest g hg).trans (mul_le_mul_right ?_ _)))
  exact (show eLpNorm g p (dx Ω) ≤ eLpNorm f p (dx Ω) + eLpNorm (f - g) p (dx Ω) by
    simpa using eLpNorm_sub_le (μ := dx Ω) (f := f) (g := f - g) hp).trans (add_le_add le_rfl hfg')

/-- Truncate an arbitrary dual test in space and amplitude. The pairing
with v is assumed integrable, as in Window.norm_le_of_test. -/
private theorem extend_test (ho : IsOpen Ω) (hv : MemLp v 2 (dx Ω)) (hC : C < ⊤)
    (hp : 1 ≤ p) (hp' : p ≤ 2)
    (htest : ∀ g : Field, SmoothTest Ω g → ‖pairing Ω v g‖ₑ ≤ C * eLpNorm g p (dx Ω))
    (hf : MemLp f p (dx Ω))
    (hi : Integrable (fun y => inner ℝ (v y) (f y)) (dx Ω)) :
    ‖pairing Ω v f‖ₑ ≤ C * eLpNorm f p (dx Ω) := by
  have : LocallyCompactSpace Ω := ho.locallyCompactSpace
  let L (n : ℕ) : Set Plane := Subtype.val '' compactCovering Ω n
  have hc (n) : IsCompact (L n) :=
    (isCompact_compactCovering Ω n).image continuous_subtypeVal
  have hs (n) : L n ⊆ Ω := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  let m := hf.aestronglyMeasurable
  let A (n : ℕ) := L n ∩ {y | ‖m.mk f y‖ ≤ (n : ℝ)}
  have hm (n) : MeasurableSet (A n) :=
    (hc n).measurableSet.inter (measurableSet_le m.stronglyMeasurable_mk.measurable.norm
      measurable_const)
  let g (n : ℕ) := (A n).indicator f
  have hg (n) : MemLp (g n) 2 (dx Ω) := by
    rw [show g n = (A n).indicator f from rfl, memLp_indicator_iff_restrict (hm n).nullMeasurableSet]
    have : IsFiniteMeasure ((dx Ω).restrict (A n)) := by
      refine isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono
        (show A n ⊆ L n from inter_subset_left)).trans_lt ?_))
      exact (Measure.restrict_le_self (μ := volume) (L n)).trans_lt (hc n).measure_lt_top
    apply MemLp.of_bound m.restrict (n:ℝ)
    filter_upwards [ae_restrict_mem (hm n), ae_restrict_of_ae m.ae_eq_mk] with y hy he
    rw [he]
    exact hy.2
  have ht : Tendsto (fun n => pairing Ω v (g n)) atTop (𝓝 (pairing Ω v f)) := by
    unfold pairing
    refine tendsto_integral_of_dominated_convergence (fun y => ‖inner ℝ (v y) (f y)‖)
      (fun n => hv.aestronglyMeasurable.inner (hg n).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      apply ae_of_all
      intro y
      by_cases hy : y ∈ A n <;> simp [g, hy]
    · filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
      obtain ⟨j,hj⟩ := exists_mem_compactCovering (⟨y,hy⟩ : Ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j,
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖m.mk f y‖)] with n hn hn'
      have hy' : y ∈ A n := ⟨⟨⟨y,hy⟩, compactCovering_subset Ω hn hj, rfl⟩, hn'⟩
      simp [g, hy']
  apply le_of_tendsto' ht.eNorm
  intro n
  refine (compact_test ho hv hC hp hp' htest (hc n) (hs n) (hg n) ?_).trans
    (mul_le_mul_right (eLpNorm_indicator_le _ (hm n).nullMeasurableSet) _)
  intro y hy
  by_contra hn
  exact hy (indicator_of_notMem (show y ∉ A n from fun h => hn h.1) f)

/-- It suffices to bound the smooth compact tests with the dual norm.
No prior Lᵠ estimate on the terminal slice is needed. -/
theorem norm_le_of_smooth (ho : IsOpen Ω) (hv : MemLp v 2 (dx Ω))
    [q.HolderConjugate p] (hp : p ≤ 2)
    (htest : ∀ g : Field, SmoothTest Ω g →
      ‖pairing Ω v g‖ₑ ≤ C * eLpNorm g p (dx Ω)) :
    eLpNorm v q (dx Ω) ≤ C := by
  rcases eq_or_lt_of_le (le_top : C ≤ ⊤) with rfl | hC
  · exact le_top
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have he (g : Field) := extend_test (f := g) ho hv hC
    (ENNReal.HolderConjugate.one_le p q) hp htest
  by_cases hq : q = ⊤
  · have hp1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq
    subst q p
    exact Window.norm_top_le_of_test hv.aestronglyMeasurable he
  have hpfin : p ≠ ⊤ := (hp.trans_lt (by finiteness)).ne
  have hconj := ENNReal.HolderConjugate.toReal_of_ne_top hq hpfin
  have h := Window.norm_le_of_test (μ := dx Ω) (C := C) hconj hv.aestronglyMeasurable
  rw [ENNReal.ofReal_toReal hq, ENNReal.ofReal_toReal hpfin] at h
  exact h he

end Finn.RestartNorm
