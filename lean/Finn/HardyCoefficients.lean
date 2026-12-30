-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SliceKernel
public import Finn.HardyTime
public import Finn.Schur

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn.HardyCoefficients

/-! The two transverse norms in Lemma 8 and their reduction to the Schur kernel. -/

def wt (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((wake (x, y))⁻¹)

def ker (d τ y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((bracket (d, y) τ ^ 3)⁻¹)

theorem measurable_wt : Measurable (Function.uncurry wt) := by
  unfold Function.uncurry wt wake
  fun_prop

theorem measurable_ker : Measurable (fun p : ℝ × ℝ × ℝ => ker p.1 p.2.1 p.2.2) := by
  unfold ker bracket radius
  fun_prop

private lemma wt_norm_eq {x : ℝ} (hx : x ≠ 0) :
    (∫⁻ y : ℝ, wt x y ^ 4) ^ (1 / 4 : ℝ) =
      ENNReal.ofReal ((2 / 3 : ℝ) ^ (1 / 4 : ℝ) * |x| ^ (-3 / 8 : ℝ)) := by
  have h (y : ℝ) : wt x y ^ 4 = ENNReal.ofReal ((Real.sqrt |x| + |y|) ^ (-4 : ℝ)) := by
    unfold wt wake
    rw [← ENNReal.ofReal_pow (by positivity), Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat]
  simp_rw [h]
  rw [HardyTime.wake_fourth_eq hx, ENNReal.ofReal_rpow_of_pos (by positivity),
    Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (abs_nonneg x),
    show (-3 / 2 : ℝ) * (1 / 4) = -3 / 8 by norm_num]

private lemma ker_norm_eq (d τ : ℝ) :
    (∫⁻ y : ℝ, ker d τ y ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) =
      eLpNorm (fun y : ℝ => (bracket (d, y) τ ^ 3)⁻¹) (4 / 3) volume := by
  have hm : Measurable (fun y : ℝ => (bracket (d, y) τ ^ 3)⁻¹) := by
    unfold bracket radius
    fun_prop
  have he (y : ℝ) : ‖(bracket (d, y) τ ^ 3)⁻¹‖ₑ = ker d τ y := by
    unfold ker bracket radius
    exact Real.eNorm_of_nonneg (by positivity)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp)
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)) hm.aestronglyMeasurable,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
  simp_rw [he]

/-- The wake norm times the time integral of the transverse kernel norm in Lemma 8. -/
theorem coefficients :
    ∃ C : ℝ, 0 < C ∧ ∀ x z : ℝ, x ≠ 0 → x ≠ z →
      (∫⁻ y : ℝ, wt x y ^ 4) ^ (1 / 4 : ℝ) *
        (∫⁻ τ in Ioi (0 : ℝ), (∫⁻ y : ℝ, ker (x - z) τ y ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (Schur.hardyKernel (x, z)) := by
  obtain ⟨A, hA, hs⟩ := SliceKernel.time_integral_slice_norm_le
  refine ⟨(2 / 3 : ℝ) ^ (1 / 4 : ℝ) * A, by positivity, fun x z hx hxz => ?_⟩
  rw [wt_norm_eq hx]
  simp_rw [ker_norm_eq]
  refine (mul_le_mul_right (hs (x - z) (sub_ne_zero.mpr hxz)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (mul_mul_mul_comm _ _ _ _)

end Finn.HardyCoefficients
