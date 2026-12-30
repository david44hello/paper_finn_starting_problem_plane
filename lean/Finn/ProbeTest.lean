-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.AnnulusInterpolate
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.ProbeTest

/-! Lemma 6, strong convergence on a fixed region. Approximate the restricted
velocity by smooth tests in a slightly larger open set. Both the weak limit
of the tests and the error in testing the velocity use L² estimates. -/

variable {S V : Set Plane}

/-- A single cutoff works for the entire sequence, and preserves the L² error bound. -/
private theorem approximate (hk : IsCompact (closure S)) (ho : IsOpen V)
    (hsub : closure S ⊆ V) {w : ℕ → Field} (hw : ∀ n, MemLp (w n) 2 volume)
    (hs : ∀ n, Function.support (w n) ⊆ S) :
    ∃ g : ℕ → Field, (∀ n, SmoothTest V (g n)) ∧
      (∀ n, eLpNorm (g n) 2 volume ≤ eLpNorm (w n) 2 volume + 1) ∧
      Tendsto (fun n => eLpNorm (w n - g n) 2 volume) atTop (𝓝 0) := by
  obtain ⟨L,hL,hSL,hLV⟩ := exists_compact_between hk ho hsub
  obtain ⟨χ,hχ,hχ01,hχs,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior isClosed_closure hSL
  have hχV : tsupport χ ⊆ V := by
    rw [tsupport, hχs]
    exact (closure_minimal interior_subset hL.isClosed).trans hLV
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n) : 0 < δ n := by unfold δ; positivity
  choose v hvc hv hvw using fun n =>
    (hw n).exist_eLpNorm_sub_le (by norm_num) (by norm_num) (hδ n)
  let g (n : ℕ) : Field := χ • v n
  have hg (n) : SmoothTest V (g n) :=
    ⟨hχ.smul (hv n), (hvc n).smul_left, (tsupport_smul_subset_left χ (v n)).trans hχV⟩
  have herr (n) : eLpNorm (w n - g n) 2 volume ≤ ENNReal.ofReal (δ n) := by
    refine (eLpNorm_mono ((hw n).aestronglyMeasurable.sub
      (hg n).1.continuous.aestronglyMeasurable) ?_).trans (hvw n)
    intro y
    have he : (w n - g n) y = χ y • (w n - v n) y := by
      by_cases hy : w n y = 0
      · simp [hy, g]
      · simp [g, (hχ1 y).mp (subset_closure (hs n hy))]
    have hy := hχ01 (mem_range_self y)
    rw [he, norm_smul, Real.norm_of_nonneg hy.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hy.2
  refine ⟨g, hg, fun n => ?_, ?_⟩
  · have he : ENNReal.ofReal (δ n) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by simp) (by positivity))
    have ht := eLpNorm_sub_le (μ := volume) (f := w n) (g := w n - g n)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [sub_sub_cancel] at ht
    exact ht.trans (add_le_add le_rfl ((herr n).trans he))
  · have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht' := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => zero_le) herr

/-- The same error estimate applies to a fixed L² field and to a bounded sequence. -/
private theorem dot_error {v w g : ℕ → Field} {C : ℝ≥0∞}
    (hC : C < ⊤) (hv : ∀ n, eLpNorm (v n) 2 volume ≤ C)
    (hw : ∀ n, MemLp (w n) 2 volume) (hg : ∀ n, MemLp (g n) 2 volume)
    (he : Tendsto (fun n => eLpNorm (w n - g n) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => Weak.dot (v n) (w n) - Weak.dot (v n) (g n)) atTop (𝓝 0) := by
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he).const_mul C.toReal
  rw [ENNReal.toReal_zero, mul_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  have hm : MemLp (v n) 2 volume :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr ((hv n).trans_lt hC)
  rw [← Tested.dot_sub_right (Tested.integrable_inner hm (hw n))
    (Tested.integrable_inner hm (hg n))]
  exact (Tested.norm_dot_le hm ((hw n).sub (hg n))).trans
    (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hC.ne (hv n)) ENNReal.toReal_nonneg)

/-- Move the restriction onto the fixed field to apply weak L⁴ convergence. -/
private theorem weak_indicator (hs : MeasurableSet S) (hk : IsCompact (closure S))
    {u : ℕ → Field} (hw : Compact.WeakZero u) {f : Field} (hf : MemLp f 2 volume) :
    Tendsto (fun n => Weak.dot f (S.indicator (u n))) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
  have hm : MemLp (S.indicator f) (4/3) volume := by
    rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
    exact (hf.restrict S).mono_exponent
      (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
  have hc : HasCompactSupport (S.indicator f) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (closure_mono Set.support_indicator_subset)
  refine (hw.2 _ hc hm).congr fun n => ?_
  change Weak.dot (u n) (S.indicator f) = _
  rw [Tested.dot_indicator_right hs, Tested.dot_indicator_right hs]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

/-- The restricted self-pairing is a genuine integral of the squared norm. -/
private theorem local_two (hs : MeasurableSet S) {f : Field} (hf : MemLp f 2 (dx S)) :
    eLpNorm f 2 (dx S) = ENNReal.ofReal (Weak.dot f (S.indicator f)) ^ (1/2 : ℝ) := by
  rw [Tested.dot_indicator_right hs, pairing,
    ofReal_integral_eq_lintegral_ofReal (Tested.integrable_inner hf hf)
      (ae_of_all _ fun _ => real_inner_self_nonneg),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, real_inner_self_eq_norm_sq,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- On a finite region use L² to bound L¹, then interpolate with the L⁸ bound. -/
private theorem six_of_two {μ : Measure Plane} [IsFiniteMeasure μ]
    {u : ℕ → Field} {B : ℝ≥0∞} (hb : B < ⊤) (h8 : ∀ n, eLpNorm (u n) 8 μ ≤ B)
    (h2 : Tendsto (fun n => eLpNorm (u n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n) 6 μ) atTop (𝓝 0) := by
  have hc : μ univ ^ (1/(1 : ℝ≥0∞).toReal - 1/(2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h1 := ENNReal.Tendsto.mul_const h2 (Or.inr hc)
  rw [zero_mul] at h1
  have hB : (B ^ (8 : ℝ)) ^ (5/7 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hb.ne).ne
  have h6 := (ENNReal.Tendsto.mul_const (h1.ennrpow_const (2/7 : ℝ))
    (Or.inr hB.ne)).ennrpow_const (1/6 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul,
    ENNReal.zero_rpow_of_pos (by norm_num)] at h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6
    (fun _ => zero_le) (fun n => ?_)
  exact Annulus.interpolate (aestronglyMeasurable_of_eLpNorm_lt_top ((h8 n).trans_lt hb))
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (by norm_num) (by norm_num)) (h8 n)

/-- Weakly null smooth L² tests in V detect strong local L⁶ convergence on S. -/
theorem strong {S V : Set Plane} (hs : MeasurableSet S) (hk : IsCompact (closure V))
    (ho : IsOpen V) (hsub : closure S ⊆ V) {u : ℕ → Field} (hw : Compact.WeakZero u)
    {A B : ℝ≥0∞} (ha : A < ⊤) (hb : B < ⊤) (h4 : ∀ n, eLpNorm (u n) 4 volume ≤ A)
    (h8 : ∀ n, eLpNorm (u n) 8 (dx S) ≤ B)
    (htest : ∀ (g : ℕ → Field) (D : ℝ≥0∞), D < ⊤ →
      (∀ n, SmoothTest V (g n) ∧ eLpNorm (g n) 2 volume ≤ D) →
      (∀ f : Field, MemLp f 2 volume → Tendsto (fun n => Weak.dot f (g n)) atTop (𝓝 0)) →
      Tendsto (fun n => Weak.dot (u n) (g n)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n) 6 (dx S)) atTop (𝓝 0) := by
  have hkS := hk.of_isClosed_subset isClosed_closure (hsub.trans subset_closure)
  have hV : volume V < ⊤ := (measure_mono subset_closure).trans_lt hk.measure_lt_top
  have : IsFiniteMeasure (dx S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono (subset_closure.trans hsub)).trans_lt hV).ne
  -- Only the restriction of u to V needs a uniform L² bound.
  let C := A * volume V ^ (1/(2 : ℝ≥0∞).toReal - 1/(4 : ℝ≥0∞).toReal)
  have hC : C < ⊤ := ENNReal.mul_lt_top ha (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hV.ne)
  have hv (n) : eLpNorm (V.indicator (u n)) 2 volume ≤ C := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (by norm_num : (2 : ℝ≥0∞) ≤ 4) (by norm_num)).trans ?_
    rw [Measure.restrict_apply_univ]
    exact mul_le_mul_left ((eLpNorm_restrict_le _ _ _ _).trans (h4 n)) _
  let w (n : ℕ) := S.indicator (u n)
  have hws (n) : Function.support (w n) ⊆ S := Set.support_indicator_subset
  have hwC (n) : eLpNorm (w n) 2 volume ≤ C := by
    refine le_trans ?_ (hv n)
    unfold w
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (subset_closure.trans hsub))
  have hw2 (n) : MemLp (w n) 2 volume :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr ((hwC n).trans_lt hC)
  obtain ⟨g,hg,hgC,herr⟩ := approximate hkS ho hsub hw2 hws
  have hg2 (n) : MemLp (g n) 2 volume :=
    (hg n).1.continuous.memLp_of_hasCompactSupport (hg n).2.1
  have hweak (f : Field) (hf : MemLp f 2 volume) :
      Tendsto (fun n => Weak.dot f (g n)) atTop (𝓝 0) := by
    have he := dot_error (v := fun _ => f) hf.eLpNorm_lt_top (fun _ => le_rfl) hw2 hg2 herr
    have ht : Tendsto (fun n => Weak.dot f (w n)) atTop (𝓝 0) := weak_indicator hs hkS hw hf
    simpa only [sub_zero, sub_sub_cancel] using ht.sub he
  have ht := htest g (C + 1) (ENNReal.add_lt_top.mpr ⟨hC, by finiteness⟩)
    (fun n => ⟨hg n, (hgC n).trans (add_le_add (hwC n) le_rfl)⟩) hweak
  -- Restore the restricted self-pairing. Both tests vanish outside V.
  have hx : Tendsto (fun n => Weak.dot (u n) (w n)) atTop (𝓝 0) := by
    have he := (dot_error (v := fun n => V.indicator (u n)) hC hv hw2 hg2 herr).add ht
    rw [zero_add] at he
    refine he.congr fun n => ?_
    have hwV : tsupport (w n) ⊆ V := (closure_mono (hws n)).trans hsub
    rw [Tested.dot_indicator_left ho.measurableSet, Tested.pairing_eq_dot ho.measurableSet hwV,
      Tested.dot_indicator_left ho.measurableSet, Tested.pairing_eq_dot ho.measurableSet (hg n).2.2,
      sub_add_cancel]
  have h2 := (ENNReal.tendsto_ofReal hx).ennrpow_const (1/2 : ℝ)
  rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine six_of_two hb h8 (h2.congr fun n => ?_)
  have hm : MemLp (u n) 2 (dx S) :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).mp (hw2 n)
  exact (local_two hs hm).symm

end Finn.ProbeTest
