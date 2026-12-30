-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

/-! Smooth H¹ fields supported in the fluid have zero trace. We cut
them off at infinity to recover the graph closure used by Finn.ZeroTrace. -/

variable {Ω : Set Plane} {f : Field}

private theorem norm_limit {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {v : ℕ → Plane → E} {w : Plane → E} {B : Plane → ℝ}
    (hm : ∀ n, Continuous (v n)) (hw : Continuous w) (hB : MemLp B 2 (dx Ω))
    (hb : ∀ n y, ‖v n y - w y‖ ≤ ‖B y‖) (hl : ∀ y, Tendsto (fun n => v n y) atTop (𝓝 (w y))) :
    Tendsto (fun n => eLpNorm (v n - w) 2 (dx Ω)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ∫⁻ y, ‖(v n - w) y‖ₑ ^ (2 : ℝ) ∂dx Ω) atTop
      (𝓝 (∫⁻ _y, (0 : ℝ≥0∞) ∂dx Ω)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun y => ‖B y‖ₑ ^ (2 : ℝ))
      (fun n => ((hm n).sub hw).measurable.eNorm.pow_const _) ?_ ?_ ?_
    · intro n
      refine ae_of_all _ fun y => ENNReal.rpow_le_rpow ?_ (by positivity)
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hb n y)
    · have h := (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by finiteness)
        hB.aestronglyMeasurable).mp hB
      rwa [ENNReal.toReal_ofNat, lt_top_iff_ne_top] at h
    · refine ae_of_all _ fun y => ?_
      simpa only [Pi.sub_apply, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num :
        (0:ℝ) < 2)] using ((hl y).sub_const (w y)).eNorm.ennrpow_const 2
  rw [lintegral_zero] at hlim
  have h := hlim.ennrpow_const (1 / 2)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
  refine h.congr fun n => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by finiteness)
    ((hm n).sub hw).aestronglyMeasurable, ENNReal.toReal_ofNat]

private theorem cont_grad (hf : ContDiff ℝ ∞ f) : Continuous (grad f) :=
  continuous_pi fun _ => (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private def dilate (χ : Plane → ℝ) (c : ℝ) : Plane → ℝ := fun y => χ (c • y)

private theorem dilate_grad {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (c : ℝ) (y : Plane) (i : Fin 2) :
    grad (dilate χ c • f) y i =
      χ (c • y) • grad f y i + (c * Dx i χ (c • y)) • f y := by
  have hd : DifferentiableAt ℝ (dilate χ c) y :=
    (hχ.differentiable (by simp) _).comp y (by fun_prop : DifferentiableAt ℝ (fun z : Plane => c • z) y)
  have he : fderiv ℝ (dilate χ c) y (axis i) = c * Dx i χ (c • y) := by
    have h := (hχ.differentiable (by simp) (c • y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul c)
    change fderiv ℝ (χ ∘ fun x => c • x) y (axis i) = _
    rw [h.fderiv]
    simp [Dx]
  rw [grad, Dx, fderiv_smul hd (hf.differentiable (by simp) y)]
  rw [← he]
  rfl

theorem smooth_zeroTrace (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ω)
    (hv : MemLp f 2 (dx Ω)) (hg : MemLp (grad f) 2 (dx Ω)) : ZeroTrace Ω f (grad f) := by
  obtain ⟨χ, _, hc, hχ, hχb, h₀⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (univ_mem : (univ : Set Plane) ∈ 𝓝 0)
  obtain ⟨D, hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let c := fun n : ℕ => (1 : ℝ) / (n + 1)
  have hp (n) : 0 < c n := by unfold c; positivity
  have hl : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v := fun n => dilate χ (c n) • f
  have hv' (n) : SmoothTest Ω (v n) := by
    have hc' : HasCompactSupport (dilate χ (c n)) :=
      hc.comp_homeomorph (Homeomorph.smulOfNeZero _ (hp n).ne')
    exact ⟨(hχ.comp (by fun_prop : ContDiff ℝ ∞ (fun z : Plane => c n • z))).smul hf,
      hc'.smul_right, (tsupport_smul_subset_right (dilate χ (c n)) f).trans hs⟩
  have hx (y : Plane) : ‖χ y - 1‖ ≤ 1 := by
    have hy := hχb (mem_range_self y)
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith [hy.1]
  have ht (y : Plane) : Tendsto (fun n => c n • y) atTop (𝓝 0) := by
    simpa using hl.smul_const y
  have htχ (y : Plane) : Tendsto (fun n => χ (c n • y)) atTop (𝓝 1) := by
    simpa [h₀, Function.comp_def] using (hχ.continuous.tendsto 0).comp (ht y)
  have hsub (a : ℝ) (x : Vec) : a • x - x = (a - 1) • x := by rw [sub_smul, one_smul]
  refine ⟨hv, hg, v, hv', norm_limit (fun n => (hv' n).1.continuous) hf.continuous hv.norm ?_ ?_,
    norm_limit (fun n => cont_grad (hv' n).1) (cont_grad hf)
      (hg.norm.add (hv.norm.const_smul D)) ?_ ?_⟩
  · intro n y
    change ‖χ (c n • y) • f y - f y‖ ≤ _
    rw [hsub, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hx _)
  · intro y
    simpa only [one_smul] using! (htχ y).smul_const (f y)
  · intro n y
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have hdx : ‖Dx i χ (c n • y)‖ ≤ D := by
      have ha : ‖axis i‖ = 1 := by fin_cases i <;> simp [axis, Prod.norm_def]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [ha, mul_one]; exact hD _)
    have hn : ‖c n‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hp n).le]
      exact div_le_self (by norm_num) (by simp)
    change ‖grad (dilate χ (c n) • f) y i - grad f y i‖ ≤ ‖‖grad f y‖ + D * ‖f y‖‖
    rw [dilate_grad hχ hf, add_sub_right_comm, hsub, Real.norm_of_nonneg (by positivity)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hx _)).trans (norm_le_pi_norm _ _)
    · rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) hn).trans hdx) (norm_nonneg _)
  · intro y
    apply tendsto_pi_nhds.mpr
    intro i
    have hd : Continuous (Dx i χ) :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hx := ((htχ y).smul_const (grad f y i)).add
      ((hl.mul ((hd.tendsto 0).comp (ht y))).smul_const (f y))
    simp only [one_smul, zero_mul, zero_smul, add_zero] at hx
    exact hx.congr fun n => (dilate_grad hχ hf (c n) y i).symm

/-- As in the compact case of Geometry.datum_of_smoothTest, it suffices
that the scalar test be compact and the velocity vanish off the fluid. -/
theorem smooth_solenoidal (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ω)
    (hd : ∀ y, divV f y = 0) : Solenoidal Ω f := by
  intro q hq
  have hc (i : Fin 2) := contDiff_euclidean.mp hf i
  have he (i : Fin 2) (y : Plane) : Dx i f y i = Dx i (fun z => f z i) y := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
      (hf.differentiable (by simp) y).hasFDerivAt
    exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (axis i)) h.fderiv).symm
  have ha (i : Fin 2) : Integrable (fun y => f y i * Dx i q y) :=
    ((hc i).continuous.mul ((hq.1.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hq.2.1.fderiv_apply ℝ (axis i)).mul_left
  have hb (i : Fin 2) : Integrable (fun y => Dx i f y i * q y) := by
    simp_rw [he]
    exact ((((hc i).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hq.1.continuous).integrable_of_hasCompactSupport hq.2.1.mul_left
  have hi (i : Fin 2) : (∫ y, f y i * Dx i q y) = -(∫ y, Dx i f y i * q y) := by
    have hb' := hb i
    simp_rw [he] at hb' ⊢
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun y => f y i) (g := q) (v := axis i) hb' (ha i)
      (((hc i).continuous.mul hq.1.continuous).integrable_of_hasCompactSupport hq.2.1.mul_left)
      (fun y _ => (hc i).differentiable (by simp) y)
      (fun y _ => hq.1.differentiable (by simp) y)
  unfold dx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_finsetSum _ (fun i _ => ha i)]
  · simp_rw [hi]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hb i)]
    unfold divV at hd
    simp [← Finset.sum_mul, hd]
  · intro y hy
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy)]

end Finn.EnergyTest
