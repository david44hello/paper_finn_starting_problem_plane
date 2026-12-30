-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.StokesColumnProofMollify

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.StokesColumnProof

/-! The value and its first derivative can be approximated in different
Lebesgue spaces. To control the cutoff error at infinity we also assume
the value belongs to the space of its derivative. -/

variable {p q : ℝ≥0∞} {f w : Field}

private theorem dominated (hp : 1 ≤ p) (ht : p ≠ ⊤) {v : ℕ → Field} {B : Plane → ℝ}
    (hc : ∀ n, Continuous (v n)) (hf : Continuous f) (hb : MemLp B p volume)
    (h : ∀ n y, ‖v n y - f y‖ ≤ ‖B y‖)
    (hl : ∀ y, Tendsto (fun n => v n y) atTop (𝓝 (f y))) :
    Tendsto (fun n => eLpNorm (v n - f) p volume) atTop (𝓝 0) := by
  have h0 := (zero_lt_one.trans_le hp).ne'
  have hpos := ENNReal.toReal_pos h0 ht
  have he : Tendsto (fun n => ∫⁻ y, ‖(v n - f) y‖ₑ ^ p.toReal) atTop
      (𝓝 (∫⁻ _ : Plane, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun y => ‖B y‖ₑ ^ p.toReal)
      (fun n => ((hc n).sub hf).measurable.eNorm.pow_const _) ?_
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top h0 ht hb.eLpNorm_lt_top).ne ?_
    · exact fun n => ae_of_all _ fun y => ENNReal.rpow_le_rpow
        (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h n y)) hpos.le
    · refine ae_of_all _ fun y => ?_
      simpa only [Pi.sub_apply, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hpos] using
        ((hl y).sub_const (f y)).eNorm.ennrpow_const p.toReal
  rw [lintegral_zero] at he
  have hlim := he.ennrpow_const (1 / p.toReal)
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos)] at hlim
  exact hlim.congr fun n =>
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht ((hc n).sub hf).aestronglyMeasurable).symm

private def cutoff : ContDiffBump (0 : Plane) := ⟨1,2,one_pos,one_lt_two⟩

private def cut (c : ℝ) (f : Field) : Field := (fun x => cutoff (c • x)) • f

private theorem cut_dx (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : Plane) :
    Dx 0 (cut c f) x = cutoff (c • x) • Dx 0 f x +
      (c * Dx 0 (⇑cutoff) (c • x)) • f x := by
  have hd := ((cutoff.contDiff (n := ⊤)).differentiable (by simp) (c • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c)
  have he : fderiv ℝ (fun y => cutoff (c • y)) x (axis 0) = c * Dx 0 (⇑cutoff) (c • x) := by
    change fderiv ℝ (⇑cutoff ∘ fun y => c • y) x (axis 0) = _
    rw [hd.fderiv]
    simp [Dx]
  have hd' : DifferentiableAt ℝ (fun y => cutoff (c • y)) x := hd.differentiableAt
  rw [Dx, cut, fderiv_smul hd' (hf.differentiable (by simp) x), ← he]
  rfl

private theorem cut_limit (hp : 1 ≤ p) (ht : p ≠ ⊤) (hq : 1 ≤ q) (hu : q ≠ ⊤)
    (hs : ContDiff ℝ ∞ f) (hf : MemLp f p volume) (hg : MemLp f q volume)
    (hd : MemLp (Dx 0 f) q volume) :
    ∃ z : ℕ → Field, (∀ n, SmoothTest univ (z n)) ∧
      Tendsto (fun n => eLpNorm (z n - f) p volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Dx 0 (z n) - Dx 0 f) q volume) atTop (𝓝 0) := by
  let c := fun n : ℕ => (1:ℝ) / (n+1)
  have hc (n) : 0 < c n := by unfold c; positivity
  have hl : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz (n) : SmoothTest univ (cut (c n) f) := by
    have h : HasCompactSupport (fun y => cutoff (c n • y)) :=
      cutoff.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ (hc n).ne')
    exact ⟨(cutoff.contDiff.comp (contDiff_id.const_smul (c n))).smul hs,
      h.smul_right, subset_univ _⟩
  have hD {v : Field} (hv : ContDiff ℝ ∞ v) : Continuous (Dx 0 v) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχ : Continuous (Dx 0 (⇑cutoff)) :=
    ((cutoff.contDiff (n := ⊤)).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M,hM⟩ := (cutoff.hasCompactSupport.fderiv_apply ℝ (axis 0)).exists_bound_of_continuous hχ
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hδ (y : Plane) : Tendsto (fun n => c n • y) atTop (𝓝 0) := by simpa using hl.smul_const y
  have h1 (y : Plane) : Tendsto (fun n => cutoff (c n • y)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, cutoff.one_of_mem_closedBall
      (Metric.mem_closedBall_self cutoff.rIn_pos.le)] using (cutoff.continuous.tendsto 0).comp (hδ y)
  have hb (x : Plane) (u : Vec) : ‖cutoff x • u - u‖ ≤ ‖u‖ := by
    rw [show cutoff x • u - u = (cutoff x - 1) • u by rw [sub_smul,one_smul], norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr cutoff.le_one)]
    linarith [show 0 ≤ cutoff x from cutoff.nonneg]
  refine ⟨_, hz, dominated hp ht (fun n => (hz n).1.continuous) hs.continuous hf.norm ?_ ?_,
    dominated hq hu (fun n => hD (hz n).1) (hD hs) (hd.norm.add (hg.norm.const_smul M)) ?_ ?_⟩
  · intro n y
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hb (c n • y) (f y)
  · intro y
    simpa only [one_smul] using! (h1 y).smul_const (f y)
  · intro n y
    have hcn : ‖c n‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hc n).le]
      exact div_le_self zero_le_one (by simp)
    change ‖Dx 0 (cut (c n) f) y - Dx 0 f y‖ ≤ ‖‖Dx 0 f y‖ + M * ‖f y‖‖
    rw [cut_dx hs, add_sub_right_comm, Real.norm_of_nonneg (by positivity)]
    refine (norm_add_le _ _).trans (add_le_add (hb _ _) ?_)
    rw [norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hcn).trans (hM _)) (norm_nonneg _)
  · intro y
    simp only [cut_dx hs]
    have h := ((h1 y).smul_const (Dx 0 f y)).add
      ((hl.mul ((hχ.tendsto 0).comp (hδ y))).smul_const (f y))
    simpa only [Function.comp_def, one_smul, zero_mul, zero_smul, add_zero] using h

private theorem combine (hp : 1 ≤ p) {v z : ℕ → Field} {ε : ℕ → ℝ≥0∞}
    (he : Tendsto ε atTop (𝓝 0)) (hb : ∀ n, eLpNorm (z n - v n) p volume < ε n)
    (hv : Tendsto (fun n => eLpNorm (v n - f) p volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (z n - f) p volume) atTop (𝓝 0) := by
  have hlim := he.add hv
  rw [zero_add] at hlim
  refine tendsto_const_nhds.squeeze hlim (fun _ => bot_le) fun n => ?_
  rw [← sub_add_sub_cancel (z n) (v n) f]
  exact (eLpNorm_add_le hp).trans (add_le_add (hb n).le le_rfl)

/-- Density in the mixed graph norm on the whole plane. We mollify
both entries with the same kernel, then choose one compact cutoff
per scale which controls the two errors simultaneously. -/
theorem graph_density (hp : 1 ≤ p) (ht : p ≠ ⊤) (hq : 1 ≤ q) (hu : q ≠ ⊤)
    (hf : MemLp f p volume) (hg : MemLp f q volume) (hw : MemLp w q volume)
    (hd : ∀ g, SmoothTest univ g → pairing univ w g = -pairing univ f (Dx 0 g)) :
    ∃ z : ℕ → Field, (∀ n, SmoothTest univ (z n)) ∧
      Tendsto (fun n => eLpNorm (z n - f) p volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Dx 0 (z n) - w) q volume) atTop (𝓝 0) := by
  obtain ⟨d,_,hdp,hd0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let b : ℕ → ContDiffBump (0 : Plane) :=
    fun n => ⟨d n / 2, d n, half_pos (hdp n), half_lt_self (hdp n)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := hd0
  have he : Tendsto (fun n => ENNReal.ofReal (d n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hd0
  have hD (n) := mollify_dx (b n) (hf.locallyIntegrable hp) (hw.locallyIntegrable hq) hd
  have hcut (n : ℕ) : ∃ z : Field, SmoothTest univ z ∧
      eLpNorm (z - mollify (b n) f) p volume < ENNReal.ofReal (d n) ∧
      eLpNorm (Dx 0 z - mollify (b n) w) q volume < ENNReal.ofReal (d n) := by
    obtain ⟨z,hz,hl,hk⟩ := cut_limit hp ht hq hu
      (mollify_smooth (b n) (hf.locallyIntegrable hp))
      (mollify_mem (b n) hp ht hf) (mollify_mem (b n) hq hu hg)
      (by rw [hD]; exact mollify_mem (b n) hq hu hw)
    rw [hD] at hk
    have hε := gt_mem_nhds (ENNReal.ofReal_pos.mpr (hdp n))
    obtain ⟨i,hi,hj⟩ := ((hl.eventually hε).and (hk.eventually hε)).exists
    exact ⟨z i,hz i,hi,hj⟩
  choose z hz h1 h2 using hcut
  exact ⟨z,hz,combine hp he h1 (mollify_limit hb hp ht hf),
    combine hq he h2 (mollify_limit hb hq hu hw)⟩

/-- Restrict the approximants of the zero extensions. Compact tests
can cross the boundary. The measurable hull preserves the measure
and avoids any geometric hypothesis on the domain. -/
theorem graph_density_on {Ω : Set Plane} (hp : 1 ≤ p) (ht : p ≠ ⊤) (hq : 1 ≤ q) (hu : q ≠ ⊤)
    (hf : MemLp f p (dx Ω)) (hg : MemLp f q (dx Ω)) (hw : MemLp w q (dx Ω))
    (hd : ∀ g, SmoothTest univ g → pairing Ω w g = -pairing Ω f (Dx 0 g)) :
    ∃ z : ℕ → Field, (∀ n, SmoothTest univ (z n)) ∧
      Tendsto (fun n => eLpNorm (z n - f) p (dx Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Dx 0 (z n) - w) q (dx Ω)) atTop (𝓝 0) := by
  let S := toMeasurable volume Ω
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hμ : volume.restrict S = dx Ω := Measure.restrict_toMeasurable_of_sfinite Ω
  have hm {v : Field} {r : ℝ≥0∞} (h : MemLp v r (dx Ω)) : MemLp (S.indicator v) r volume := by
    rwa [memLp_indicator_iff_restrict hs.nullMeasurableSet, hμ]
  have he (v g : Field) : pairing univ (S.indicator v) g = pairing Ω v g := by
    unfold pairing
    rw [← hμ, dx, Measure.restrict_univ, ← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  have restrict {v : Field} {r : ℝ≥0∞} {u : ℕ → Field}
      (h : Tendsto (fun n => eLpNorm (u n - S.indicator v) r volume) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (u n - v) r (dx Ω)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze h (fun _ => bot_le) fun n => ?_
    rw [← hμ]
    refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := S)))
    apply le_of_eq
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    simp only [Pi.sub_apply, indicator_of_mem hx]
  obtain ⟨z,hz,hl,hD⟩ := graph_density hp ht hq hu (hm hf) (hm hg) (hm hw)
    (fun g h => by rw [he, he, hd _ h])
  exact ⟨z,hz,restrict hl,restrict hD⟩

end Finn.StokesColumnProof
