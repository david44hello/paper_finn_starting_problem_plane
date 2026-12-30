-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal

namespace Finn.Schur

/-- The kernel in the last step of Lemma 8. -/
def hardyKernel (p : ℝ × ℝ) : ℝ :=
  |p.1| ^ (-3 / 8 : ℝ) * |p.1 - p.2| ^ (-5 / 8 : ℝ)

/-- The Schur weight for Lemma 8, positive off the origin. -/
def hardyWeight (x : ℝ) : ℝ := |x| ^ (-1 / 2 : ℝ)

/-- Weighted Cauchy–Schwarz on one row, including infinite integrals. -/
private theorem row_cauchy {k w g : ℝ → ℝ}
    (hk : Measurable k) (hk₀ : ∀ z, 0 ≤ k z)
    (hw : Measurable w) (hw₀ : ∀ᵐ z : ℝ, 0 < w z)
    (hg : AEMeasurable g volume) (hg₀ : ∀ᵐ z : ℝ, 0 ≤ g z) :
    (∫⁻ z : ℝ, ENNReal.ofReal (k z * g z)) ^ 2 ≤
      (∫⁻ z : ℝ, ENNReal.ofReal (k z * w z)) *
        ∫⁻ z : ℝ, ENNReal.ofReal (k z * (g z ^ 2 / w z)) := by
  have hhalf : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  rw [← ENNReal.rpow_two, ← ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ hhalf]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (ENNReal.lintegral_mul_norm_pow_le (hk.mul hw).ennreal_ofReal.aemeasurable
      (hk.aemeasurable.mul ((hg.pow_const 2).div hw.aemeasurable)).ennreal_ofReal
      hhalf hhalf (by norm_num))
  filter_upwards [hw₀, hg₀] with z hwz hgz
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hhalf,
    ← ENNReal.ofReal_mul (mul_nonneg (hk₀ z) hwz.le), mul_mul_mul_comm,
    mul_div_cancel₀ _ hwz.ne', ← sq, ← mul_pow, ENNReal.ofReal_pow (mul_nonneg (hk₀ z) hgz),
    ← ENNReal.rpow_two, ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)]

private theorem eLpNorm_sq {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 ^ 2 = ∫⁻ x : ℝ, ENNReal.ofReal (f x ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

section

variable {K : ℝ × ℝ → ℝ} {w g : ℝ → ℝ} {A B : ℝ}
    (hK : Measurable K) (hK₀ : ∀ p, 0 ≤ K p)
    (hw : Measurable w) (hw₀ : ∀ᵐ x : ℝ, 0 < w x)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ᵐ x : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (K (x, z) * w z)) ≤
      ENNReal.ofReal (A * w x))
    (hcol : ∀ᵐ z : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal (K (x, z) * w x)) ≤
      ENNReal.ofReal (B * w z))

include hK hK₀ hw hw₀ hA hB hrow hcol

/-- Squared Schur bound for an a.e. measurable input. -/
theorem schur_sq_ae (hg : AEMeasurable g volume) (hg₀ : ∀ᵐ z : ℝ, 0 ≤ g z) :
    (∫⁻ x : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (K (x, z) * g z)) ^ 2) ≤
      ENNReal.ofReal (A * B) * ∫⁻ z : ℝ, ENNReal.ofReal (g z ^ 2) := by
  -- After Cauchy–Schwarz and the row bound, the remaining integrand is
  -- K(x,z) w(x) q(z). Tonelli puts the weight w(x) in the column integral.
  let q (z : ℝ) := g z ^ 2 / w z
  have hq : AEMeasurable q volume := (hg.pow_const 2).div hw.aemeasurable
  let F (x z : ℝ) := ENNReal.ofReal (K (x, z) * w x) * ENNReal.ofReal (q z)
  have hF : AEMeasurable (Function.uncurry F) (volume.prod volume) :=
    (hK.mul (hw.comp measurable_fst)).ennreal_ofReal.aemeasurable.mul
      hq.comp_snd.ennreal_ofReal
  have rows : ∀ᵐ x : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (K (x, z) * g z)) ^ 2 ≤
      ENNReal.ofReal A * ∫⁻ z : ℝ, F x z := by
    filter_upwards [hrow] with x hx
    have hk : Measurable fun z => K (x, z) := hK.comp measurable_prodMk_left
    refine (row_cauchy hk (fun z => hK₀ (x, z)) hw hw₀ hg hg₀).trans ?_
    refine (mul_le_mul_left hx _).trans_eq ?_
    rw [ENNReal.ofReal_mul hA, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine congrArg (ENNReal.ofReal A * ·) (lintegral_congr fun z => ?_)
    unfold F q
    rw [ENNReal.ofReal_mul (hK₀ _), ENNReal.ofReal_mul (hK₀ _), mul_left_comm, mul_assoc]
  have cols : ∀ᵐ z : ℝ, (∫⁻ x : ℝ, F x z) ≤
      ENNReal.ofReal B * ENNReal.ofReal (g z ^ 2) := by
    filter_upwards [hcol, hw₀] with z hz hwz
    unfold F q
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left hz _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hB hwz.le), mul_assoc, mul_div_cancel₀ _ hwz.ne',
      ENNReal.ofReal_mul hB]
  refine (lintegral_mono_ae rows).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hF,
    ENNReal.ofReal_mul hA, mul_assoc, ← lintegral_const_mul' (ENNReal.ofReal B) _
      ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_mono_ae cols) _

/-- Continuous Schur test with possibly different row and column bounds.
The squared estimate makes sense before one knows that the output is finite a.e. -/
theorem schur_sq (hg : Measurable g) (hg₀ : ∀ᵐ z : ℝ, 0 ≤ g z) :
    (∫⁻ x : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (K (x, z) * g z)) ^ 2) ≤
      ENNReal.ofReal (A * B) * ∫⁻ z : ℝ, ENNReal.ofReal (g z ^ 2) := by
  exact schur_sq_ae hK hK₀ hw hw₀ hA hB hrow hcol hg.aemeasurable hg₀

/-- For an L² input, the defining real integral exists almost everywhere.
Its L² norm is bounded by the geometric mean of the two Schur constants times the input norm. -/
theorem schur_L2 (hg : MemLp g 2) (hg₀ : ∀ᵐ z : ℝ, 0 ≤ g z) :
    (∀ᵐ x : ℝ, Integrable (fun z => K (x, z) * g z)) ∧
    MemLp (fun x => ∫ z : ℝ, K (x, z) * g z) 2 ∧
    eLpNorm (fun x => ∫ z : ℝ, K (x, z) * g z) 2 ≤
      ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm g 2 := by
  have hs := schur_sq_ae hK hK₀ hw hw₀ hA hB hrow hcol hg.aemeasurable hg₀
  rw [← eLpNorm_sq hg.aestronglyMeasurable] at hs
  have hfin := hs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hg.eLpNorm_lt_top.ne)))
  have hm : AEMeasurable (fun p : ℝ × ℝ => K p * g p.2) (volume.prod volume) :=
    hK.aemeasurable.mul hg.aemeasurable.comp_snd
  have hpos (x : ℝ) : 0 ≤ᵐ[volume] fun z => K (x, z) * g z :=
    hg₀.mono fun z hz => mul_nonneg (hK₀ _) hz
  have hi : ∀ᵐ x : ℝ, Integrable (fun z => K (x, z) * g z) := by
    filter_upwards [ae_lt_top' (hm.ennreal_ofReal.lintegral_prod_right'.pow_const 2) hfin.ne]
      with x hx
    have hmx : AEMeasurable (fun z => K (x, z) * g z) volume :=
      (hK.comp measurable_prodMk_left).aemeasurable.mul hg.aemeasurable
    refine (lintegral_ofReal_ne_top_iff_integrable hmx.aestronglyMeasurable (hpos x)).mp ?_
    exact fun h => hx.ne (by rw [h, ENNReal.top_pow two_ne_zero])
  have hnorm : eLpNorm (fun x => ∫ z : ℝ, K (x, z) * g z) 2 ≤
      ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm g 2 := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
      ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg hA hB), eLpNorm_sq hm.aestronglyMeasurable.integral_prod_right']
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hs
    filter_upwards [hi] with x hx
    rw [ENNReal.ofReal_pow (integral_nonneg_of_ae (hpos x)),
      ofReal_integral_eq_lintegral_ofReal hx (hpos x)]
  exact ⟨hi, (memLp_iff_eLpNorm_of_pos zero_lt_two).mpr
    (hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)), hnorm⟩

end

theorem measurable_hardyKernel : Measurable hardyKernel := by
  unfold hardyKernel
  fun_prop

theorem hardyKernel_nonneg (p : ℝ × ℝ) : 0 ≤ hardyKernel p := by
  unfold hardyKernel
  positivity

theorem measurable_hardyWeight : Measurable hardyWeight := by
  unfold hardyWeight
  fun_prop

theorem hardyWeight_pos : ∀ᵐ x : ℝ, 0 < hardyWeight x := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  exact Real.rpow_pos_of_pos (abs_pos.mpr hx) _

/-- Pull out the row factor and add the exponents −3/8 and −1/8. -/
theorem hardyKernel_row {A : ℝ}
    (hrow : ∀ x : ℝ, x ≠ 0 →
      (∫⁻ z : ℝ, ENNReal.ofReal (|x - z| ^ (-5 / 8 : ℝ) * |z| ^ (-1 / 2 : ℝ))) =
        ENNReal.ofReal (A * |x| ^ (-1 / 8 : ℝ))) :
    ∀ᵐ x : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (hardyKernel (x, z) * hardyWeight z)) =
      ENNReal.ofReal (A * hardyWeight x) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  have hp := Real.rpow_nonneg (abs_nonneg x) (-3 / 8 : ℝ)
  simp only [hardyKernel, hardyWeight, mul_assoc, ENNReal.ofReal_mul hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrow x hx, ← ENNReal.ofReal_mul hp,
    mul_left_comm, ← Real.rpow_add (abs_pos.mpr hx),
    show (-3 / 8 : ℝ) + -1 / 8 = -1 / 2 by norm_num]

/-- The column carries the combined power −7/8 of the integration variable. -/
theorem hardyKernel_col {B : ℝ}
    (hcol : ∀ z : ℝ, z ≠ 0 →
      (∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (-7 / 8 : ℝ) * |x - z| ^ (-5 / 8 : ℝ))) =
        ENNReal.ofReal (B * |z| ^ (-1 / 2 : ℝ))) :
    ∀ᵐ z : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal (hardyKernel (x, z) * hardyWeight x)) =
      ENNReal.ofReal (B * hardyWeight z) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with z hz
  refine (lintegral_congr_ae ?_).trans (hcol z hz)
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  unfold hardyKernel hardyWeight
  rw [mul_right_comm, ← Real.rpow_add (abs_pos.mpr hx),
    show (-3 / 8 : ℝ) + -1 / 2 = -7 / 8 by norm_num]

section

variable {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ x : ℝ, x ≠ 0 →
      (∫⁻ z : ℝ, ENNReal.ofReal (|x - z| ^ (-5 / 8 : ℝ) * |z| ^ (-1 / 2 : ℝ))) =
        ENNReal.ofReal (A * |x| ^ (-1 / 8 : ℝ)))
    (hcol : ∀ z : ℝ, z ≠ 0 →
      (∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (-7 / 8 : ℝ) * |x - z| ^ (-5 / 8 : ℝ))) =
        ENNReal.ofReal (B * |z| ^ (-1 / 2 : ℝ)))

include hA hB hrow hcol

/-- Lemma 8, final one-dimensional estimate, conditional on the two power integrals. -/
theorem hardyKernel_sq {g : ℝ → ℝ} (hg : Measurable g) (hg₀ : ∀ᵐ z : ℝ, 0 ≤ g z) :
    (∫⁻ x : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (hardyKernel (x, z) * g z)) ^ 2) ≤
      ENNReal.ofReal (A * B) * ∫⁻ z : ℝ, ENNReal.ofReal (g z ^ 2) := by
  exact schur_sq measurable_hardyKernel hardyKernel_nonneg measurable_hardyWeight
    hardyWeight_pos hA hB ((hardyKernel_row hrow).mono fun _ h => h.le)
    ((hardyKernel_col hcol).mono fun _ h => h.le) hg hg₀

/-- The one-dimensional step of Lemma 8, including a.e. convergence of the kernel integral. -/
theorem hardyKernel_L2 {g : ℝ → ℝ} (hg : MemLp g 2) (hg₀ : ∀ᵐ z : ℝ, 0 ≤ g z) :
    (∀ᵐ x : ℝ, Integrable (fun z => hardyKernel (x, z) * g z)) ∧
    MemLp (fun x => ∫ z : ℝ, hardyKernel (x, z) * g z) 2 ∧
    eLpNorm (fun x => ∫ z : ℝ, hardyKernel (x, z) * g z) 2 ≤
      ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm g 2 := by
  exact schur_L2 measurable_hardyKernel hardyKernel_nonneg measurable_hardyWeight
    hardyWeight_pos hA hB ((hardyKernel_row hrow).mono fun _ h => h.le)
    ((hardyKernel_col hcol).mono fun _ h => h.le) hg hg₀

end

end Finn.Schur
