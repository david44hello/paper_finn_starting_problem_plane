-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.Energy

/-! ## Section 6. Bounded energy -/

/-- Eliminate the auxiliary quantity `j` at a fixed time. The two weights
`1 - C * ε ^ 2` and `C * ε ^ 2` cancel its coefficient exactly. -/
theorem absorb_auxiliary {C ε d e j : ℝ} (hC : 0 < C)
    (hsmall : (4 + C) * (C * ε ^ 2) ≤ 1)
    (he : e ≤ 2 * d ^ 2 + C * ε ^ 2 * (e + j))
    (hj : j ≤ C * (d ^ 2 + ε ^ 2 * (e + j) + e ^ 2)) :
    e ≤ 3 * d ^ 2 + 2 * C ^ 2 * ε ^ 2 * e ^ 2 := by
  have ha : 0 ≤ C * ε ^ 2 := by positivity
  have ha' : 4 * (C * ε ^ 2) ≤ 1 := by
    linarith only [hsmall, mul_nonneg hC.le ha]
  have hweighted : (1 - 2 * C * ε ^ 2) * (e - 3 * d ^ 2) ≤ C ^ 2 * ε ^ 2 * e ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1 - C * ε ^ 2 by linarith only [ha']),
      mul_le_mul_of_nonneg_left hj ha, mul_le_mul_of_nonneg_right hsmall (sq_nonneg d)]
  by_contra! h
  have hgap : 0 ≤ e - 3 * d ^ 2 := by
    linarith only [h, show 0 ≤ 2 * C ^ 2 * ε ^ 2 * e ^ 2 by positivity]
  linarith only [h, hweighted, mul_le_mul_of_nonneg_right ha' hgap]

/-- Take `δ = √(1 / ((4 + C) * C))` and `c = √(1 / (64 * C ^ 2))`.
Continuity of the energy excludes a crossing of `4 * d ^ 2`, with no
regularity assumption on `J`. -/
theorem bounded_energy (C : ℝ) (hC : 0 < C) :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ d > (0 : ℝ), ∀ ε ∈ Icc 0 δ, ε * d ≤ c →
      ∀ E J : ℝ → ℝ, (∀ T ≥ 0, 0 ≤ E T) → (∀ T ≥ 0, 0 ≤ J T) →
      ContinuousOn E (Ici 0) → E 0 = d ^ 2 →
      (∀ T ≥ 0, E T ≤ 2 * d ^ 2 + C * ε ^ 2 * (E T + J T)) →
      (∀ T ≥ 0, J T ≤ C * (d ^ 2 + ε ^ 2 * (E T + J T) + E T ^ 2)) →
      ∀ T ≥ 0, E T < 4 * d ^ 2 := by
  refine ⟨√(1 / ((4 + C) * C)), by positivity, √(1 / (64 * C ^ 2)), by positivity, ?_⟩
  intro d hd ε hε hεd E J _hE₀ _hJ₀ hcont hinit hE hJ T hT
  have hsmall : (4 + C) * (C * ε ^ 2) ≤ 1 := by
    rw [← mul_assoc, mul_comm, ← le_div_iff₀ (by positivity : 0 < (4 + C) * C)]
    exact (Real.le_sqrt hε.1 (by positivity)).mp hε.2
  have hprod : (ε * d) ^ 2 * (64 * C ^ 2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp
      ((Real.le_sqrt (mul_nonneg hε.1 hd.le) (by positivity)).mp hεd)
  by_contra! hcross
  have hstart : E 0 ≤ 4 * d ^ 2 := by
    rw [hinit]
    linarith only [sq_nonneg d]
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hT (hcont.mono Icc_subset_Ici_self)
    (show 4 * d ^ 2 ∈ Icc (E 0) (E T) from ⟨hstart, hcross⟩)
  have hbarrier := absorb_auxiliary hC hsmall (hE s hs.1) (hJ s hs.1)
  rw [heq] at hbarrier
  linarith only [hbarrier, mul_le_mul_of_nonneg_right hprod (sq_nonneg d), pow_pos hd 2]

/-! ## Section 6. Decay of the integral on a moving unit interval -/

/-- A uniform finite bound on the cumulative mass bounds the entire half-line.
The masses up to `t` and `t - 1` then have the same finite limit. -/
theorem lintegral_bound_and_tendsto_eta {g : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hg : AEMeasurable g (volume.restrict (Ici 0)))
    (hbound : ∀ T ≥ 0, (∫⁻ s in Icc 0 T, g s) ≤ M) :
    (∫⁻ s in Ici 0, g s) ≤ M ∧
      Tendsto (fun t : ℝ => ∫⁻ s in Ioc (t - 1) t, g s) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => ∫⁻ s in Icc 0 t, g s) atTop
      (𝓝 (∫⁻ s in Ici 0, g s)) := by
    have hcover : AECover (volume.restrict (Ici (0 : ℝ))) atTop (fun t : ℝ => Iic t) :=
      aecover_Iic tendsto_id
    refine (hcover.lintegral_tendsto_of_countably_generated hg).congr fun t => ?_
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ici_inter_Iic]
  have htotal : (∫⁻ s in Ici 0, g s) ≤ M :=
    le_of_tendsto hlim ((eventually_ge_atTop 0).mono hbound)
  refine ⟨htotal, ?_⟩
  have hshift : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hdiff := ENNReal.Tendsto.sub hlim (hlim.comp hshift) (Or.inl (ne_top_of_le_ne_top hM htotal))
  rw [tsub_self] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hdisj : Disjoint (Icc 0 (t - 1)) (Ioc (t - 1) t) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1
  have hfin : (∫⁻ s in Icc 0 (t - 1), g s) ≠ ∞ :=
    ne_top_of_le_ne_top hM (hbound _ (sub_nonneg.mpr ht))
  simp only [Function.comp_apply]
  rw [← Icc_union_Ioc_eq_Icc (sub_nonneg.mpr ht) (sub_le_self t zero_le_one),
    lintegral_union measurableSet_Ioc hdisj, ENNReal.add_sub_cancel_left hfin]

/-- For nonnegative, locally integrable `g`, the energy estimate gives global
integrability and decay of the paper's `η(t) = ∫ s in t - 1..t, g s`.
The hypothesis `hE` is the conclusion of `bounded_energy`. -/
theorem integrableOn_and_tendsto_eta {E g : ℝ → ℝ} {d K : ℝ}
    (hE₀ : ∀ T ≥ 0, 0 ≤ E T) (hE : ∀ T ≥ 0, E T < 4 * d ^ 2)
    (hg₀ : ∀ t ≥ 0, 0 ≤ g t) (hg : LocallyIntegrableOn g (Ici 0))
    (hbound : ∀ T ≥ 0, (∫ s in (0 : ℝ)..T, g s) ≤ K * E T ^ 2) :
    IntegrableOn g (Ici 0) ∧
      Tendsto (fun t : ℝ => ∫ s in t - 1..t, g s) atTop (𝓝 0) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ici 0)] g :=
    ae_restrict_of_forall_mem measurableSet_Ici hg₀
  have hprefix : ∀ T ≥ 0, (∫⁻ s in Icc 0 T, ENNReal.ofReal (g s)) ≤
      ENNReal.ofReal (|K| * (4 * d ^ 2) ^ 2) := by
    intro T hT
    have hi : IntegrableOn g (Icc 0 T) :=
      hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hnn),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    exact ENNReal.ofReal_le_ofReal <| (hbound T hT).trans <|
      mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (hE₀ T hT) (hE T hT).le 2)
        (sq_nonneg _) (abs_nonneg K)
  obtain ⟨htotal, hlim⟩ := lintegral_bound_and_tendsto_eta ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal hprefix
  have hgi : IntegrableOn g (Ici 0) :=
    ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
      (htotal.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [ENNReal.toReal_zero] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hsub : Ioc (t - 1) t ⊆ Ici 0 := fun _ hx => (sub_nonneg.mpr ht).trans hx.1.le
  rw [intervalIntegral.integral_of_le (sub_le_self t zero_le_one),
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae_restrict_of_subset hsub hnn)
      (hgi.mono_set hsub).aestronglyMeasurable]
  rfl

end Finn.Energy
