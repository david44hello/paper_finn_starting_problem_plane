-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

/-!
# Time integrals of the drifting kernel

Lemma 4 (1) and (2) of the starting problem in the plane. We work with
nonnegative Lebesgue integrals throughout. The estimate at large radii uses
one integrable majorant for all allowed translations of the kernel.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Finn.TimeKernel

/-! ## One-dimensional integrals -/

private theorem lintegral_rpow_tail {a r : ℝ} (ha : a < -1) (hr : 0 < r) :
    (∫⁻ t in Ioi r, ENNReal.ofReal (t ^ a)) =
      ENNReal.ofReal (-(r ^ (a + 1)) / (a + 1)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi r)] fun t : ℝ => t ^ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hr.trans (mem_Ioi.mp ht)).le a
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hr) hnn,
    integral_Ioi_rpow_of_lt ha hr]

/-- Fold the two half-lines around `a`, then start the integral at `r`. -/
private theorem lintegral_abs_add (a r : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t : ℝ, f (|a - t| + r)) = 2 * ∫⁻ t in Ioi r, f t := by
  have hl : (fun t => a + r - t) ⁻¹' Ioi r = Iio a := by
    ext t
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro h <;> linarith
  have hr : (fun t => t - (a - r)) ⁻¹' Ioi r = Ioi a := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  calc
    _ = ∫⁻ t in Iic a ∪ Ioi a, f (|a - t| + r) := by rw [Iic_union_Ioi, Measure.restrict_univ]
    _ = _ := by
      rw [lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl), two_mul,
        ← restrict_Iio_eq_restrict_Iic]
      congr 1
      · rw [← (volume.measurePreserving_sub_left (a + r)).setLIntegral_comp_preimage
          measurableSet_Ioi hf, hl]
        apply setLIntegral_congr_fun measurableSet_Iio
        intro t ht
        dsimp only
        rw [abs_of_pos (sub_pos.mpr (mem_Iio.mp ht)), add_sub_right_comm]
      · rw [← (measurePreserving_sub_right volume (a - r)).setLIntegral_comp_preimage
          measurableSet_Ioi hf, hr]
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [abs_of_neg (sub_neg.mpr (mem_Ioi.mp ht)), neg_sub]
        congr 1
        ring

private theorem lintegral_inv_pow_tail (j : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi r, ENNReal.ofReal ((t ^ (2 + j))⁻¹)) ≤
      ENNReal.ofReal ((r ^ (1 + j))⁻¹) := by
  have hj : -((2 + j : ℕ) : ℝ) < -1 := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) j)]
  calc
    _ = ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (-((2 + j : ℕ) : ℝ))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [Real.rpow_neg (hr.trans (mem_Ioi.mp ht)).le, Real.rpow_natCast]
    _ ≤ _ := by
      rw [lintegral_rpow_tail hj hr,
        show -((2 + j : ℕ) : ℝ) + 1 = -((1 + j : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hr.le, Real.rpow_natCast, neg_div_neg_eq]
      apply ENNReal.ofReal_le_ofReal
      exact div_le_self (by positivity) (by push_cast; simp)

/-- The moving peak at `a` has integrated size at most `2 / r^(1+j)`. -/
theorem lintegral_profile_le (j : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ t : ℝ, ENNReal.ofReal (((|a - t| + r) ^ (2 + j))⁻¹)) ≤
      ENNReal.ofReal (2 * (r ^ (1 + j))⁻¹) := by
  rw [lintegral_abs_add a r (f := fun t => ENNReal.ofReal ((t ^ (2 + j))⁻¹))
    (by fun_prop), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (lintegral_inv_pow_tail j hr) _

/-! ## Lower bounds for the bracket and the near-field integral -/

private theorem abs_fst_le (w : Plane) : |w.1| ≤ radius w :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem abs_snd_le (w : Plane) : |w.2| ≤ radius w :=
  Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem sqrt_le_bracket (w : Plane) (τ : ℝ) : Real.sqrt τ ≤ bracket w τ :=
  le_add_of_nonneg_left (Real.sqrt_nonneg _)

/-- Up to time one, the square root bounds the displacement.
For longer times, the square root alone is at least one. -/
theorem min_radius_le_bracket (w : Plane) {τ : ℝ} (hτ : 0 ≤ τ) :
    min (radius w) 1 ≤ bracket w τ := by
  rcases le_total τ 1 with h | h
  · refine (min_le_left _ _).trans ?_
    unfold bracket
    refine le_trans ?_ (add_le_add_right (Real.le_sqrt_self_iff.mpr h) _)
    have hx := (le_abs_self _).trans (abs_fst_le (w - (τ, 0)))
    simp only [radius, Prod.fst_sub, Prod.snd_sub, sub_zero] at hx ⊢
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [Real.sq_sqrt (show 0 ≤ (w.1 - τ) ^ 2 + w.2 ^ 2 by positivity),
      mul_le_mul_of_nonneg_right hx hτ]
  · exact (min_le_right _ _).trans ((Real.one_le_sqrt.mpr h).trans (sqrt_le_bracket w τ))

private theorem lintegral_inv_sqrt_cube {r : ℝ} (hr : 0 < r) :
    (∫⁻ τ in Ioi (r ^ 2), ENNReal.ofReal ((Real.sqrt τ ^ 3)⁻¹)) =
      ENNReal.ofReal (2 * r⁻¹) := by
  have hr' := pow_pos hr 2
  calc
    _ = ∫⁻ τ in Ioi (r ^ 2), ENNReal.ofReal (τ ^ (-(3 / 2 : ℝ))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro τ hτ
      have ht := (hr'.trans (mem_Ioi.mp hτ)).le
      dsimp only
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht, Real.rpow_neg ht]
      norm_num
    _ = _ := by
      rw [lintegral_rpow_tail (by norm_num) hr',
        show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hr'.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
      congr 1
      ring

/-- Lemma 4 (1), small radii and one derivative. The two time intervals
split at `radius w ^ 2` contribute at most `1 / radius w` and `2 / radius w`. -/
theorem lintegral_bracket_small {w : Plane} (hw : 0 < radius w) (hw₁ : radius w ≤ 1) :
    (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((bracket w τ ^ 3)⁻¹)) ≤
      ENNReal.ofReal (3 * (radius w)⁻¹) := by
  have h₁ : (∫⁻ τ in Ioc 0 (radius w ^ 2), ENNReal.ofReal ((bracket w τ ^ 3)⁻¹)) ≤
      ENNReal.ofReal ((radius w)⁻¹) := by
    calc
      _ ≤ ∫⁻ _τ in Ioc 0 (radius w ^ 2), ENNReal.ofReal ((radius w ^ 3)⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
        have h := min_radius_le_bracket w hτ.1.le
        rw [min_eq_left hw₁] at h
        exact ENNReal.ofReal_le_ofReal
          (inv_anti₀ (pow_pos hw 3) (pow_le_pow_left₀ hw.le h _))
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
  have h₂ : (∫⁻ τ in Ioi (radius w ^ 2), ENNReal.ofReal ((bracket w τ ^ 3)⁻¹)) ≤
      ENNReal.ofReal (2 * (radius w)⁻¹) := by
    rw [← lintegral_inv_sqrt_cube hw]
    refine setLIntegral_mono' measurableSet_Ioi fun τ hτ => ?_
    have ht := Real.sqrt_pos.mpr ((pow_pos hw 2).trans (mem_Ioi.mp hτ))
    exact ENNReal.ofReal_le_ofReal
      (inv_anti₀ (pow_pos ht 3) (pow_le_pow_left₀ ht.le (sqrt_le_bracket w τ) _))
  rw [← Ioc_union_Ioi_eq_Ioi (sq_nonneg (radius w)),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ## Uniform comparison with a one-dimensional profile -/

private theorem wake_pos {y : Plane} (hy : 0 < radius y) : 0 < wake y := by
  unfold wake
  by_cases h₁ : y.1 = 0
  · have h₂ : y.2 ≠ 0 := by
      intro h₂
      simp [radius, h₁, h₂] at hy
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr h₂)
  · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (abs_pos.mpr h₁)) (abs_nonneg _)

private theorem sqrt_abs_le (x : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.sqrt |x| ≤ Real.sqrt τ + (|x - τ| + 1) / 2 := by
  have hx : |x| ≤ |x - τ| + τ := by
    simpa only [sub_add_cancel, abs_of_nonneg hτ] using abs_add_le (x - τ) τ
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith only [hx, Real.sq_sqrt hτ, sq_nonneg (|x - τ| - 1),
    mul_nonneg (Real.sqrt_nonneg τ) (show 0 ≤ |x - τ| + 1 by positivity)]

/-- One comparison for both parts of the lemma. The profile is independent
of `z`, so the same estimate holds after taking the supremum over shifts. -/
theorem profile_le_bracket {y z : Plane} {R τ : ℝ} (hz : radius z ≤ R)
    (hyz : 1 / 2 ≤ radius (y - z)) (hτ : 0 ≤ τ) :
    |y.1 - τ| + wake y ≤ (4 + 5 * R) * bracket (y - z) τ := by
  have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans hz
  have hb : 1 / 2 ≤ bracket (y - z) τ :=
    (le_min hyz (by norm_num)).trans (min_radius_le_bracket _ hτ)
  have h₁ : |y.1 - τ| ≤ radius (y - z - (τ, 0)) + R := by
    calc
      _ = |(y - z - (τ, 0)).1 + z.1| := by simp only [Prod.fst_sub]; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_fst_le _) ((abs_fst_le z).trans hz))
  have h₂ : |y.2| ≤ radius (y - z - (τ, 0)) + R := by
    calc
      _ = |(y - z - (τ, 0)).2 + z.2| := by simp
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_snd_le _) ((abs_snd_le z).trans hz))
  have h₃ := mul_le_mul_of_nonneg_left hb hR
  unfold wake
  unfold bracket at hb h₃ ⊢
  linarith only [h₁, h₂, h₃, hb, sqrt_abs_le y.1 hτ, Real.sqrt_nonneg τ]

private theorem inv_pow_le {p c b : ℝ} (hp : 0 < p) (hc : 0 < c) (h : p ≤ c * b) (n : ℕ) :
    (b ^ n)⁻¹ ≤ c ^ n * (p ^ n)⁻¹ := by
  rw [← div_eq_mul_inv, ← inv_div, ← div_pow]
  exact inv_anti₀ (pow_pos (div_pos hp hc) _)
    (pow_le_pow_left₀ (div_pos hp hc).le ((div_le_iff₀' hc).mpr h) _)

/-! ## Time integrals, including a supremum over shifts -/

/-- At a zero of the denominator, the real reciprocal takes its minimum value
after applying `ofReal`. At all other times it is continuous. -/
theorem lowerSemicontinuous_inv_bracket (w : Plane) (n : ℕ) :
    LowerSemicontinuous fun τ => ENNReal.ofReal ((bracket w τ ^ n)⁻¹) := by
  intro τ
  by_cases h : bracket w τ ^ n = 0
  · intro b hb
    simp [h] at hb
  · have hc : ContinuousAt (fun t => bracket w t ^ n) τ := by
      unfold bracket radius
      fun_prop
    exact (ENNReal.continuous_ofReal.continuousAt.comp' (hc.inv₀ h)).lowerSemicontinuousAt

/-- The time integrand is measurable even for an uncountable set of shifts. -/
theorem measurable_iSup_bracket (y : Plane) (s : Set Plane) (n : ℕ) :
    Measurable fun τ => ⨆ z ∈ s, ENNReal.ofReal ((bracket (y - z) τ ^ n)⁻¹) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_biSup fun z _ => lowerSemicontinuous_inv_bracket (y - z) n

/-- Time integral with arbitrary derivative order and translation radius.
The uniform profile is integrated only after taking the pointwise supremum. -/
theorem lintegral_iSup_bracket_le (j : ℕ) {y : Plane} (hy : 0 < radius y)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ τ in Ioi (0 : ℝ), ⨆ z ∈ {z : Plane | radius z ≤ R ∧ 1 / 2 ≤ radius (y - z)},
      ENNReal.ofReal ((bracket (y - z) τ ^ (2 + j))⁻¹)) ≤
      ENNReal.ofReal (2 * (4 + 5 * R) ^ (2 + j) * (wake y ^ (1 + j))⁻¹) := by
  let C := 4 + 5 * R
  have hC : 0 < C := by unfold C; positivity
  have hw := wake_pos hy
  calc
    _ ≤ ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (C ^ (2 + j)) *
        ENNReal.ofReal (((|y.1 - τ| + wake y) ^ (2 + j))⁻¹) := by
      refine setLIntegral_mono' measurableSet_Ioi fun τ hτ => ?_
      refine iSup_le fun z => iSup_le fun hz => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (inv_pow_le (by positivity) hC
        (profile_le_bracket hz.1 hz.2 (mem_Ioi.mp hτ).le) _)
    _ ≤ ENNReal.ofReal (C ^ (2 + j)) * ENNReal.ofReal (2 * (wake y ^ (1 + j))⁻¹) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
        (lintegral_profile_le j y.1 hw)) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_comm _ (2 : ℝ)]

/-- Lemma 4 (1), large radii. The constant is uniform for `j = 0, 1`. -/
theorem lintegral_bracket_large {j : ℕ} (hj : j ≤ 1) {w : Plane} (hw : 1 / 2 ≤ radius w) :
    (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((bracket w τ ^ (2 + j))⁻¹)) ≤
      ENNReal.ofReal (128 * (wake w ^ (1 + j))⁻¹) := by
  have hw' : 0 < radius w := by linarith
  have hwake := wake_pos hw'
  refine le_trans ?_ ((lintegral_iSup_bracket_le j hw' (le_refl 0)).trans ?_)
  · refine lintegral_mono fun τ => le_iSup_of_le (0 : Plane) (le_iSup_of_le ?_ ?_)
    · exact ⟨by simp [radius], by simpa only [sub_zero] using hw⟩
    · simp only [sub_zero, le_refl]
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 2 * (4 + 5 * (0 : ℝ)) ^ 3 := by
        gcongr
        · norm_num
        · omega
      _ = _ := by norm_num

/-- Lemma 4 (2), with the supremum inside the time integral. -/
theorem lintegral_iSup_bracket {j : ℕ} (hj : j ≤ 1) {y : Plane} (hy : 2 ≤ radius y) :
    (∫⁻ τ in Ioi (0 : ℝ), ⨆ z ∈ {z : Plane | radius z ≤ 2 ∧ 1 / 2 ≤ radius (y - z)},
      ENNReal.ofReal ((bracket (y - z) τ ^ (2 + j))⁻¹)) ≤
      ENNReal.ofReal (5488 * (wake y ^ (1 + j))⁻¹) := by
  have hy' : 0 < radius y := by linarith
  have hwake := wake_pos hy'
  refine (lintegral_iSup_bracket_le j hy' (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 2 * (4 + 5 * (2 : ℝ)) ^ 3 := by
      gcongr
      · norm_num
      · omega
    _ = _ := by norm_num

end Finn.TimeKernel
