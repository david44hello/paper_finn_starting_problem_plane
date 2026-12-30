-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Finn.WakeMass

/-! ## Wake integrals in Lemma 4(3)

Both bounds use Lebesgue measure on `Plane` and take `{r : ℝ} (hr : 0 < r)`.
* `lintegral_wake_inv_sq_lt` bounds the integral of the inverse square over
  `wake z < r` by `ENNReal.ofReal (32 * r)`.
* `lintegral_wake_inv_four_ge` bounds the integral of the inverse fourth power over
  `r ≤ wake z` by `ENNReal.ofReal (64 / r)`.
-/

/-- For nonnegative radii the bounding rectangle has side lengths `2 * r^2` and `2 * r`. -/
private theorem volume_wake_le (r : ℝ) :
    volume {z : Plane | wake z ≤ r} ≤ ENNReal.ofReal (4 * r ^ 3) := by
  calc
    _ ≤ volume (Icc (-(r ^ 2)) (r ^ 2) ×ˢ Icc (-r) r) := by
      apply measure_mono
      intro z hz
      change Real.sqrt |z.1| + |z.2| ≤ r at hz
      have hx : Real.sqrt |z.1| ≤ r := (le_add_of_nonneg_right (abs_nonneg _)).trans hz
      have hy : |z.2| ≤ r := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hz
      exact ⟨abs_le.mp (Real.sqrt_le_iff.mp hx).2, abs_le.mp hy⟩
    _ = _ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        sub_neg_eq_add, sub_neg_eq_add, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private def shell (a : ℝ) : Set Plane := {z | a ≤ wake z ∧ wake z ≤ 2 * a}

/-- Bound the integrand by its value at the inner radius and use the outer rectangle. -/
private theorem lintegral_shell_le (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ z in shell a, ENNReal.ofReal ((wake z ^ k)⁻¹)) ≤
      ENNReal.ofReal (32 * a ^ 3 / a ^ k) := by
  have hvol : volume (shell a) ≤ ENNReal.ofReal (4 * (2 * a) ^ 3) :=
    le_trans (measure_mono fun _ hz => hz.2) (volume_wake_le (2 * a))
  calc
    _ ≤ ∫⁻ _ in shell a, ENNReal.ofReal ((a ^ k)⁻¹) := by
      apply setLIntegral_mono measurable_const
      exact fun z hz => ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos ha k)
        (pow_le_pow_left₀ ha.le hz.1 k))
    _ ≤ ENNReal.ofReal ((a ^ k)⁻¹) * ENNReal.ofReal (4 * (2 * a) ^ 3) := by
      rw [setLIntegral_const]
      exact mul_le_mul_right hvol _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Closed shells may overlap. Subadditivity suffices, and the zero level is null. -/
private theorem lintegral_le_of_shell_cover (s : Set Plane) (k : ℕ) (a : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n, 0 < a n)
    (hcover : ∀ z ∈ s, 0 < wake z → ∃ n, z ∈ shell (a n))
    (hbound : ∀ n, 32 * a n ^ 3 / a n ^ k = C / 2 / 2 ^ n) :
    (∫⁻ z in s, ENNReal.ofReal ((wake z ^ k)⁻¹)) ≤ ENNReal.ofReal C := by
  have hpos : ∀ᵐ z : Plane, 0 < wake z := by
    simpa [ae_iff, not_lt] using volume_wake_le 0
  calc
    _ ≤ ∫⁻ z in ⋃ n, shell (a n), ENNReal.ofReal ((wake z ^ k)⁻¹) := by
      apply lintegral_mono_set'
      filter_upwards [hpos] with z hz
      exact fun hzs => mem_iUnion.mpr (hcover z hzs hz)
    _ ≤ ∑' n, ∫⁻ z in shell (a n), ENNReal.ofReal ((wake z ^ k)⁻¹) :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C / 2 / 2 ^ n) :=
      tsum_le_tsum fun n =>
        (lintegral_shell_le k (ha n)).trans_eq (congrArg ENNReal.ofReal (hbound n))
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_two' C),
        tsum_geometric_two']

/-- Lemma 4(3), inner mass. Take successive shells inward from radius `r`. -/
theorem lintegral_wake_inv_sq_lt {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : Plane in {z | wake z < r}, ENNReal.ofReal ((wake z ^ 2)⁻¹)) ≤
      ENNReal.ofReal (32 * r) := by
  refine lintegral_le_of_shell_cover _ 2 (fun n => r / 2 / 2 ^ n)
    (by positivity) (fun n => by positivity) ?_ ?_
  · intro z hz hpos
    change wake z < r at hz
    obtain ⟨n, hlo, hhi⟩ :=
      exists_nat_pow_near ((one_le_div hpos).mpr hz.le) (by norm_num : (1 : ℝ) < 2)
    rw [le_div_iff₀ hpos] at hlo
    rw [div_lt_iff₀ hpos, pow_succ] at hhi
    refine ⟨n, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), div_le_iff₀ (by norm_num)]
      linarith only [hhi]
    · rw [show 2 * (r / 2 / 2 ^ n) = r / 2 ^ n by ring, le_div_iff₀ (by positivity)]
      rwa [mul_comm]
  · intro n
    field_simp

/-- Lemma 4(3), outer mass. The first shell includes the boundary `wake z = r`. -/
theorem lintegral_wake_inv_four_ge {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : Plane in {z | r ≤ wake z}, ENNReal.ofReal ((wake z ^ 4)⁻¹)) ≤
      ENNReal.ofReal (64 / r) := by
  refine lintegral_le_of_shell_cover _ 4 (fun n => 2 ^ n * r)
    (by positivity) (fun n => by positivity) ?_ ?_
  · intro z hz _
    obtain ⟨n, hlo, hhi⟩ :=
      exists_nat_pow_near ((one_le_div hr).mpr (show r ≤ wake z from hz))
        (by norm_num : (1 : ℝ) < 2)
    rw [le_div_iff₀ hr] at hlo
    rw [div_lt_iff₀ hr, pow_succ', mul_assoc] at hhi
    exact ⟨n, hlo, hhi.le⟩
  · intro n
    field_simp
    ring

end Finn.WakeMass
