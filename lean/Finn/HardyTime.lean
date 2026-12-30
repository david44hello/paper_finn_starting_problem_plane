-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn.HardyTime

/-- The positive half-line integral after translating the power by a positive amount. -/
theorem lintegral_add_rpow_Ioi {a p : ℝ} (ha : 0 < a) (hp : p < -1) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((a + t) ^ p)) =
      ENNReal.ofReal (a ^ (p + 1) / -(p + 1)) := by
  have hpre : (fun t : ℝ => a + t) ⁻¹' Ioi a = Ioi 0 := by
    ext t
    simp
  have hshift := (measurePreserving_add_left volume a).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft a) (fun t => ENNReal.ofReal (t ^ p)) (Ioi a)
  rw [hpre] at hshift
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi a)] fun t : ℝ => t ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.trans (mem_Ioi.mp ht)).le _
  rw [hshift, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt hp ha) hnonneg, integral_Ioi_rpow_of_lt hp ha,
    neg_div, div_neg]

/-- The exact integral of a shifted power of the distance to the origin. -/
theorem lintegral_add_abs_rpow {a p : ℝ} (ha : 0 < a) (hp : p < -1) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((a + |z|) ^ p)) =
      ENNReal.ofReal (2 * (a ^ (p + 1) / -(p + 1))) := by
  let f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal ((a + |z|) ^ p)
  have hpos : (∫⁻ z in Ioi 0, f z) = ENNReal.ofReal (a ^ (p + 1) / -(p + 1)) := by
    rw [← lintegral_add_rpow_Ioi ha hp]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    simp only [f, abs_of_pos (mem_Ioi.mp hz)]
  have hneg : (∫⁻ z in Iio 0, f z) = ∫⁻ z in Ioi 0, f z := by
    have hpre : (fun z : ℝ => -z) ⁻¹' Ioi 0 = Iio 0 := by
      ext z
      simp
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      measurableEmbedding_neg f (Ioi 0)
    rw [hpre] at h
    simpa only [f, abs_neg] using h
  have hn : 0 ≤ a ^ (p + 1) / -(p + 1) :=
    div_nonneg (Real.rpow_nonneg ha.le _) (by linarith)
  rw [← lintegral_add_compl f (measurableSet_Ioi (a := 0)), compl_Ioi,
    ← restrict_Iio_eq_restrict_Iic, hneg, hpos, two_mul, ENNReal.ofReal_add hn hn]

/-- Fourth power of the transverse weight in Lemma 8, with the exact coefficient. -/
theorem wake_fourth_eq {x : ℝ} (hx : x ≠ 0) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((Real.sqrt |x| + |z|) ^ (-4 : ℝ))) =
      ENNReal.ofReal ((2 / 3) * |x| ^ (-3 / 2 : ℝ)) := by
  rw [lintegral_add_abs_rpow (Real.sqrt_pos.2 (abs_pos.mpr hx)) (by norm_num),
    ← Real.rpow_div_two_eq_sqrt _ (abs_nonneg x)]
  apply congrArg ENNReal.ofReal
  norm_num
  ring

theorem wake_fourth_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, x ≠ 0 →
      (∫⁻ z : ℝ, ENNReal.ofReal ((Real.sqrt |x| + |z|) ^ (-4 : ℝ))) ≤
        ENNReal.ofReal (C * |x| ^ (-3 / 2 : ℝ)) :=
  ⟨2 / 3, by norm_num, fun _ hx => (wake_fourth_eq hx).le⟩

/- Near τ = 0 and for |x| ≤ 1, replace |x|² by the smaller |x|⁵.
   This makes the integrated power (|x|⁵)^(-1/8) match the desired decay. -/
private lemma denominator_cases {x t : ℝ} (ht : 0 < t) :
    (1 / 3 : ℝ) * Real.sqrt (|x| ^ 5 + t) ≤ |x - t| + Real.sqrt t ∨
    (1 / 3 : ℝ) * (Real.sqrt |x| + |x - t|) ≤ |x - t| + Real.sqrt t := by
  have hd := abs_nonneg (x - t)
  have hs := Real.sqrt_nonneg t
  have hsq := Real.sq_sqrt ht.le
  by_cases ht' : |x| ≤ 2 * t
  · right
    have h : Real.sqrt |x| ≤ 2 * Real.sqrt t :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith
  have hx : |x| ≤ 2 * |x - t| := by
    have h := abs_add_le (x - t) t
    rw [sub_add_cancel, abs_of_pos ht] at h
    linarith
  rcases le_total 1 |x| with hlarge | hsmall
  · right
    linarith [Real.sqrt_le_self_iff.mpr (Or.inr hlarge)]
  · left
    have hpow : |x| ^ 5 ≤ |x| ^ 2 :=
      pow_le_pow_of_le_one (abs_nonneg x) hsmall (by decide)
    have h : Real.sqrt (|x| ^ 5 + t) ≤ |x| + Real.sqrt t := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg (abs_nonneg x) hs]
    linarith

private lemma scaled_rpow_le {s d : ℝ} (hs : 0 < s) (h : 1 / 3 * s ≤ d) :
    ENNReal.ofReal (d ^ (-9 / 4 : ℝ)) ≤
      ENNReal.ofReal ((1 / 3 : ℝ) ^ (-9 / 4 : ℝ)) * ENNReal.ofReal (s ^ (-9 / 4 : ℝ)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) hs.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num))

private lemma time_majorant {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    ENNReal.ofReal ((|x - t| + Real.sqrt t) ^ (-9 / 4 : ℝ)) ≤
      ENNReal.ofReal ((1 / 3 : ℝ) ^ (-9 / 4 : ℝ)) *
        (ENNReal.ofReal ((|x| ^ 5 + t) ^ (-9 / 8 : ℝ)) +
          ENNReal.ofReal ((Real.sqrt |x| + |x - t|) ^ (-9 / 4 : ℝ))) := by
  rw [mul_add]
  rcases denominator_cases (x := x) ht with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
    have hle := scaled_rpow_le (by positivity) h
    rw [← Real.rpow_div_two_eq_sqrt _ (by positivity),
      show (-9 / 4 : ℝ) / 2 = -9 / 8 by norm_num] at hle
    exact hle
  · exact (scaled_rpow_le (by positivity) h).trans (le_add_of_nonneg_left zero_le)

private lemma initial_integral_eq {x : ℝ} (hx : x ≠ 0) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((|x| ^ 5 + t) ^ (-9 / 8 : ℝ))) =
      ENNReal.ofReal (8 * |x| ^ (-5 / 8 : ℝ)) := by
  rw [lintegral_add_rpow_Ioi (pow_pos (abs_pos.mpr hx) 5) (by norm_num),
    ← Real.rpow_natCast_mul (abs_nonneg x)]
  apply congrArg ENNReal.ofReal
  norm_num
  ring

private lemma translated_integral_le {x : ℝ} (hx : x ≠ 0) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt |x| + |x - t|) ^ (-9 / 4 : ℝ))) ≤
      ENNReal.ofReal ((8 / 5) * |x| ^ (-5 / 8 : ℝ)) := by
  let f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal ((Real.sqrt |x| + |z|) ^ (-9 / 4 : ℝ))
  calc
    _ ≤ ∫⁻ t : ℝ, f (x - t) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z : ℝ, f z := lintegral_sub_left_eq_self f x
    _ = _ := by
      unfold f
      rw [lintegral_add_abs_rpow (Real.sqrt_pos.2 (abs_pos.mpr hx)) (by norm_num),
        ← Real.rpow_div_two_eq_sqrt _ (abs_nonneg x)]
      apply congrArg ENNReal.ofReal
      norm_num
      ring

/-- The single time integral in Lemma 8, with an explicit uniform constant. -/
theorem time_integral_le_explicit {x : ℝ} (hx : x ≠ 0) :
    (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((|x - τ| + Real.sqrt τ) ^ (-9 / 4 : ℝ))) ≤
      ENNReal.ofReal (((1 / 3 : ℝ) ^ (-9 / 4 : ℝ) * (48 / 5)) * |x| ^ (-5 / 8 : ℝ)) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi
    (fun t ht => time_majorant hx (mem_Ioi.mp ht))) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
    initial_integral_eq hx]
  refine le_trans (mul_le_mul_right (add_le_add_right (translated_integral_le hx) _) _) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  apply congrArg ENNReal.ofReal
  ring

/-- Lemma 8 of the plane paper, time integral estimate for every nonzero longitudinal point. -/
theorem time_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, x ≠ 0 →
      (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((|x - τ| + Real.sqrt τ) ^ (-9 / 4 : ℝ))) ≤
        ENNReal.ofReal (C * |x| ^ (-5 / 8 : ℝ)) :=
  ⟨(1 / 3 : ℝ) ^ (-9 / 4 : ℝ) * (48 / 5), by positivity, fun _ hx => time_integral_le_explicit hx⟩

end Finn.HardyTime
