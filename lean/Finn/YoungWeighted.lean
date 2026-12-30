-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Finn.YoungWeighted

/-- Cauchy–Schwarz on a row, splitting the kernel into powers 2/3 and 1/3. -/
private theorem row {k f : ℝ → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ z, k z * f z) ^ 2 ≤
      (∫⁻ z, k z ^ (4 / 3 : ℝ)) * ∫⁻ z, k z ^ (2 / 3 : ℝ) * f z ^ 2 := by
  have hhalf : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  rw [← ENNReal.rpow_two, ← ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ hhalf]
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_))
    (ENNReal.lintegral_mul_norm_pow_le (hk.pow_const (4 / 3 : ℝ)).aemeasurable
      ((hk.pow_const (2 / 3 : ℝ)).fun_mul (hf.pow_const (2 : ℕ))).aemeasurable
      hhalf hhalf (by norm_num))
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hhalf, ← mul_assoc,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (4 / 3 : ℝ) + 2 / 3 = 2 by norm_num, ENNReal.rpow_two, ← mul_pow,
    ← ENNReal.rpow_two, ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)]

/-- Cauchy–Schwarz on a column after interchanging the two integrals. -/
private theorem column {w k : ℝ → ℝ≥0∞} (hw : Measurable w) (hk : Measurable k) :
    (∫⁻ y, w y ^ 2 * k y ^ (2 / 3 : ℝ)) ≤
      (∫⁻ y, w y ^ 4) ^ (1 / 2 : ℝ) * (∫⁻ y, k y ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hpow (x : ℝ≥0∞) : (x ^ (2 / 3 : ℝ)) ^ 2 = x ^ (4 / 3 : ℝ) := by
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  simpa only [Pi.mul_apply, ENNReal.rpow_two, hpow, ← pow_mul, show 2 * 2 = 4 from rfl]
    using ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (hw.pow_const (2 : ℕ)).aemeasurable (hk.pow_const (2 / 3 : ℝ)).aemeasurable

/-- Weighted Young inequality in the transverse variable of Lemma 8.
All three factors and the convolution may take infinite values. -/
theorem weighted (w k f : ℝ → ℝ≥0∞)
    (hw : Measurable w) (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ y : ℝ, (w y * ∫⁻ z : ℝ, k (y - z) * f z) ^ 2) ^ (1 / 2 : ℝ) ≤
      (∫⁻ y : ℝ, w y ^ 4) ^ (1 / 4 : ℝ) *
        (∫⁻ y : ℝ, k y ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) *
        (∫⁻ y : ℝ, f y ^ 2) ^ (1 / 2 : ℝ) := by
  let K := ∫⁻ x, k x ^ (4 / 3 : ℝ)
  let W := ∫⁻ y, w y ^ 4
  let F (y z : ℝ) := w y ^ 2 * k (y - z) ^ (2 / 3 : ℝ) * f z ^ 2
  have hF : Measurable (Function.uncurry F) :=
    (((hw.comp measurable_fst).pow_const (2 : ℕ)).mul
      ((hk.comp (measurable_fst.sub measurable_snd)).pow_const (2 / 3 : ℝ))).mul
      ((hf.comp measurable_snd).pow_const (2 : ℕ))
  have rows (y : ℝ) : (w y * ∫⁻ z, k (y - z) * f z) ^ 2 ≤ K * ∫⁻ z, F y z := by
    have hky : Measurable fun z => k (y - z) := hk.comp (measurable_const.sub measurable_id)
    have h := row hky hf
    rw [lintegral_sub_left_eq_self (fun x => k x ^ (4 / 3 : ℝ)) y] at h
    rw [mul_pow]
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [mul_left_comm, ← lintegral_const_mul (w y ^ 2)
      ((hky.pow_const (2 / 3 : ℝ)).fun_mul (hf.pow_const (2 : ℕ)))]
    simp only [K, F, mul_assoc]
  have cols (z : ℝ) : (∫⁻ y, F y z) ≤ W ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) * f z ^ 2 := by
    have hkz : Measurable fun y => k (y - z) := hk.comp (measurable_id.sub measurable_const)
    have h := column hw hkz
    rw [lintegral_sub_right_eq_self (fun x => k x ^ (4 / 3 : ℝ)) z] at h
    unfold F
    rw [lintegral_mul_const _ ((hw.pow_const (2 : ℕ)).fun_mul (hkz.pow_const (2 / 3 : ℝ)))]
    exact mul_le_mul_left h _
  calc
    _ ≤ (K * ((W ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) * ∫⁻ z, f z ^ 2)) ^ (1 / 2 : ℝ) := by
      refine ENNReal.rpow_le_rpow ((lintegral_mono rows).trans ?_) (by norm_num)
      rw [lintegral_const_mul K (hF.lintegral_prod_right (ν := volume)),
        lintegral_lintegral_swap hF.aemeasurable,
        ← lintegral_const_mul _ (hf.pow_const (2 : ℕ))]
      exact mul_le_mul_right (lintegral_mono cols) _
    _ = _ := by
      rw [← mul_assoc, mul_left_comm K]
      have hK : K * K ^ (1 / 2 : ℝ) = K ^ (3 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
      rw [hK, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
        show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num]

end Finn.YoungWeighted
