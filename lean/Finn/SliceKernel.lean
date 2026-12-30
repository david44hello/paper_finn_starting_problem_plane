-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.HardyTime

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn.SliceKernel

/-! Transverse and time estimates for the kernel in the proof of Lemma 8. -/

private lemma slice_sq_le (x z τ : ℝ) :
    (|x - τ| + Real.sqrt τ + |z|) ^ 2 ≤ 2 * bracket (x, z) τ ^ 2 := by
  simp only [bracket, radius, Prod.fst_sub, Prod.snd_sub, sub_zero]
  have hx : |x - τ| ≤ Real.sqrt ((x - τ) ^ 2 + z ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine add_sq_le.trans ?_
  rw [sq_abs]
  nlinarith only [sq_abs (x - τ), Real.sq_sqrt (show 0 ≤ (x - τ) ^ 2 + z ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg τ)]

private lemma slice_rpow_le {τ : ℝ} (hτ : 0 < τ) (x z : ℝ) :
    ‖(bracket (x, z) τ ^ 3)⁻¹‖ₑ ^ (4 / 3 : ℝ) ≤
      ENNReal.ofReal 4 * ENNReal.ofReal ((|x - τ| + Real.sqrt τ + |z|) ^ (-4 : ℝ)) := by
  have hb : 0 < bracket (x, z) τ :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hτ)
  have hd : 0 < |x - τ| + Real.sqrt τ + |z| := by positivity
  rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast_mul hb.le,
    show ((3 : ℕ) : ℝ) * -(4 / 3) = -4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hb.le, Real.rpow_neg hd.le, Real.rpow_ofNat, Real.rpow_ofNat,
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h := pow_le_pow_left₀ (sq_nonneg _) (slice_sq_le x z τ) 2
  convert h using 1 <;> ring

/-- Integrating the fourth power majorant in the transverse variable. -/
private lemma slice_lintegral_le {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (∫⁻ z : ℝ, ‖(bracket (x, z) τ ^ 3)⁻¹‖ₑ ^ (4 / 3 : ℝ)) ≤
      ENNReal.ofReal ((8 / 3) * (|x - τ| + Real.sqrt τ) ^ (-3 : ℝ)) := by
  refine (lintegral_mono (slice_rpow_le hτ x)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    HardyTime.lintegral_add_abs_rpow (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  apply le_of_eq
  apply congrArg ENNReal.ofReal
  norm_num
  ring

/-- The transverse kernel estimate in Lemma 8 with an explicit constant. -/
theorem slice_norm_le_explicit {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    eLpNorm (fun z : ℝ => (bracket (x, z) τ ^ 3)⁻¹) (4 / 3) volume ≤
      ENNReal.ofReal ((8 / 3 : ℝ) ^ (3 / 4 : ℝ) * (|x - τ| + Real.sqrt τ) ^ (-9 / 4 : ℝ)) := by
  have hm : AEStronglyMeasurable (fun z : ℝ => (bracket (x, z) τ ^ 3)⁻¹) volume := by
    apply Measurable.aestronglyMeasurable
    unfold bracket radius
    fun_prop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp)
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)) hm,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
  refine (ENNReal.rpow_le_rpow (slice_lintegral_le hτ x) (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul (by positivity), show (-3 : ℝ) * (3 / 4) = -9 / 4 by norm_num]

/-- Uniform transverse bound for every positive time and every longitudinal point. -/
theorem slice_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ x : ℝ,
      eLpNorm (fun z : ℝ => (bracket (x, z) τ ^ 3)⁻¹) (4 / 3) volume ≤
        ENNReal.ofReal (C * (|x - τ| + Real.sqrt τ) ^ (-9 / 4 : ℝ)) :=
  ⟨(8 / 3 : ℝ) ^ (3 / 4 : ℝ), by positivity, fun _ hτ => slice_norm_le_explicit hτ⟩

/-- Time integral of the transverse norm at a nonzero longitudinal displacement. -/
theorem time_integral_slice_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, x ≠ 0 →
      (∫⁻ τ in Ioi (0 : ℝ), eLpNorm (fun z : ℝ => (bracket (x, z) τ ^ 3)⁻¹) (4 / 3) volume) ≤
        ENNReal.ofReal (C * |x| ^ (-5 / 8 : ℝ)) := by
  obtain ⟨A, hA, hs⟩ := slice_norm_le
  obtain ⟨B, hB, ht⟩ := HardyTime.time_integral_le
  refine ⟨A * B, mul_pos hA hB, fun x hx => ?_⟩
  refine (setLIntegral_mono' measurableSet_Ioi (fun τ hτ => hs τ (mem_Ioi.mp hτ) x)).trans ?_
  simp_rw [ENNReal.ofReal_mul hA.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc, ENNReal.ofReal_mul hA.le]
  exact mul_le_mul_right (ht x hx) _

end Finn.SliceKernel
