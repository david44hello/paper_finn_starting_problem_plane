-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn.Bilinear

/-! Lemma 4(3). The two mass bounds are used at the single scale `wake y / 2`. -/

theorem wake_add_le (u v : Plane) : wake (u + v) ≤ wake u + wake v := by
  have hs : Real.sqrt |u.1 + v.1| ≤ Real.sqrt |u.1| + Real.sqrt |v.1| := by
    apply (Real.sqrt_le_left (by positivity)).2
    refine (abs_add_le _ _).trans ?_
    rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  unfold wake
  rw [Prod.fst_add, Prod.snd_add, add_add_add_comm]
  exact add_le_add hs (abs_add_le _ _)

theorem wake_pos_of_radius_pos {w : Plane} (hw : 0 < radius w) : 0 < wake w := by
  by_cases hx : w.1 = 0
  · have hy : w.2 ≠ 0 := by
      intro h
      simp [radius, hx, h] at hw
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (abs_pos.mpr hy)
  · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (abs_pos.mpr hx)) (abs_nonneg _)

theorem wake_sq_le_four_mul_radius {w : Plane} (hw : radius w ≤ 1) :
    wake w ^ 2 ≤ 4 * radius w := by
  have hx : |w.1| ≤ radius w := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hy : |w.2| ≤ radius w := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hy' : |w.2| ^ 2 ≤ radius w :=
    (pow_le_of_le_one (abs_nonneg _) (hy.trans hw) (by decide : 2 ≠ 0)).trans hy
  unfold wake
  linarith only [hx, hy', Real.sq_sqrt (abs_nonneg w.1),
    two_mul_le_add_sq (Real.sqrt |w.1|) |w.2|]

/-- The comparison also holds at the origin under the real inverse convention. -/
theorem kappa_le_four_mul_inv_wake_sq (w : Plane) : kappa w ≤ 4 * (wake w ^ 2)⁻¹ := by
  unfold kappa
  split_ifs with h
  · exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hrad : 0 ≤ radius w := Real.sqrt_nonneg _
  rcases hrad.eq_or_lt with hzero | hw
  · rw [← hzero, inv_zero]
    positivity
  rw [← one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ hw (pow_pos (wake_pos_of_radius_pos hw) 2), one_mul]
  exact wake_sq_le_four_mul_radius (by linarith)

/- We sum this function at z and y - z. The first branch bounds the product
when one point is near the origin. The second gives one term of AM-GM. -/
private def majorant (r : ℝ) (z : Plane) : ℝ :=
  if wake z < r then 4 * (r ^ 2)⁻¹ * (wake z ^ 2)⁻¹ else 2 * (wake z ^ 4)⁻¹

private theorem majorant_nonneg (r : ℝ) (z : Plane) : 0 ≤ majorant r z := by
  unfold majorant
  split <;> positivity

private theorem near_bound {u v : Plane} {r : ℝ} (hr : 0 < r)
    (hu : r ≤ wake u) (hv : wake v < r) :
    4 * (wake u ^ 2)⁻¹ * (wake v ^ 2)⁻¹ ≤ majorant r v := by
  rw [majorant, ite_eq_left hv]
  have h : (wake u ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le hu _)
  gcongr

private theorem pair_bound {u v : Plane} {r : ℝ} (hr : 0 < r)
    (hsum : 2 * r ≤ wake u + wake v) :
    4 * (wake u ^ 2)⁻¹ * (wake v ^ 2)⁻¹ ≤ majorant r u + majorant r v := by
  by_cases hv : wake v < r
  · exact (near_bound hr (by linarith) hv).trans (le_add_of_nonneg_left (majorant_nonneg _ _))
  by_cases hu : wake u < r
  · rw [mul_right_comm]
    exact (near_bound hr (le_of_not_gt hv) hu).trans (le_add_of_nonneg_right (majorant_nonneg _ _))
  -- Both points are far. Apply AM-GM to the inverse squares.
  simp only [majorant, ite_eq_right hu, ite_eq_right hv]
  have h := two_mul_le_add_sq ((wake u ^ 2)⁻¹) ((wake v ^ 2)⁻¹)
  rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul] at h
  norm_num at h
  linarith only [h]

private theorem kernel_bound {y : Plane} (hy : 0 < wake y) (z : Plane) :
    kappa (y - z) * (wake z ^ 2)⁻¹ ≤
      majorant (wake y / 2) (y - z) + majorant (wake y / 2) z := by
  refine (mul_le_mul_of_nonneg_right (kappa_le_four_mul_inv_wake_sq _) (by positivity)).trans
    (pair_bound (by positivity) ?_)
  simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    using wake_add_le (y - z) z

private theorem measurable_near (r : ℝ) : MeasurableSet {z : Plane | wake z < r} := by
  unfold wake
  exact measurableSet_lt (by fun_prop) measurable_const

private theorem measurable_majorant (r : ℝ) : Measurable (majorant r) := by
  unfold majorant
  refine Measurable.ite (measurable_near r) ?_ ?_ <;> unfold wake <;> fun_prop

variable {C : ℝ} (hC : 0 < C)
  (hnear : ∀ r : ℝ, 0 < r →
    (∫⁻ z : Plane in {z | wake z < r}, ENNReal.ofReal ((wake z ^ 2)⁻¹)) ≤
      ENNReal.ofReal (C * r))
  (hfar : ∀ r : ℝ, 0 < r →
    (∫⁻ z : Plane in {z | r ≤ wake z}, ENNReal.ofReal ((wake z ^ 4)⁻¹)) ≤
      ENNReal.ofReal (C / r))
include hC hnear hfar

private theorem lintegral_majorant_le {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : Plane, ENNReal.ofReal (majorant r z)) ≤ ENNReal.ofReal (6 * C / r) := by
  have hcompl : {z : Plane | wake z < r}ᶜ = {z : Plane | r ≤ wake z} := by
    ext z
    simp
  calc
    _ = (∫⁻ z : Plane in {z | wake z < r},
          ENNReal.ofReal (4 * (r ^ 2)⁻¹ * (wake z ^ 2)⁻¹)) +
        (∫⁻ z : Plane in {z | r ≤ wake z}, ENNReal.ofReal (2 * (wake z ^ 4)⁻¹)) := by
      rw [← hcompl]
      simp only [majorant, apply_ite ENNReal.ofReal]
      exact lintegral_piecewise (measurable_near r).nullMeasurableSet _ _
    _ ≤ ENNReal.ofReal (4 * (r ^ 2)⁻¹) * ENNReal.ofReal (C * r) +
        ENNReal.ofReal 2 * ENNReal.ofReal (C / r) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (r ^ 2)⁻¹),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add (mul_le_mul_right (hnear r hr) _) (mul_le_mul_right (hfar r hr) _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp
      ring

/-- The convolution estimate on the entire plane whenever the wake length is positive. -/
theorem lintegral_kappa_mul_inv_wake_sq_le (y : Plane) (hy : 0 < wake y) :
    (∫⁻ z : Plane, ENNReal.ofReal (kappa (y - z) * (wake z ^ 2)⁻¹)) ≤
      ENNReal.ofReal (24 * C / wake y) := by
  let r := wake y / 2
  have hr : 0 < r := half_pos hy
  let f : Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (majorant r z)
  have hf : Measurable f := (measurable_majorant r).ennreal_ofReal
  have hmass : (∫⁻ z, f z) ≤ ENNReal.ofReal (6 * C / r) :=
    lintegral_majorant_le hC hnear hfar hr
  calc
    _ ≤ ∫⁻ z : Plane, f (y - z) + f z :=
      lintegral_mono fun z =>
        (ENNReal.ofReal_le_ofReal (kernel_bound hy z)).trans ENNReal.ofReal_add_le
    _ = (∫⁻ z, f z) + (∫⁻ z, f z) := by
      rw [lintegral_add_right _ hf, lintegral_sub_left_eq_self f y]
    _ ≤ ENNReal.ofReal (6 * C / r) + ENNReal.ofReal (6 * C / r) := add_le_add hmass hmass
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      unfold r
      ring

/-- Lemma 4(3), with the explicit constant `24 * C`. -/
theorem setLIntegral_kappa_mul_inv_wake_sq_le (y : Plane) (hy : 2 ≤ radius y) :
    (∫⁻ z : Plane in {z | 2 ≤ radius z},
      ENNReal.ofReal (kappa (y - z) * (wake z ^ 2)⁻¹)) ≤
      ENNReal.ofReal (24 * C / wake y) :=
  (setLIntegral_le_lintegral _ _).trans
    (lintegral_kappa_mul_inv_wake_sq_le hC hnear hfar y
      (wake_pos_of_radius_pos (by linarith)))

/-- A single positive constant works for all exterior points. -/
theorem exists_kappa_convolution_bound :
    ∃ C' : ℝ, 0 < C' ∧ ∀ y : Plane, 2 ≤ radius y →
      (∫⁻ z : Plane in {z | 2 ≤ radius z},
        ENNReal.ofReal (kappa (y - z) * (wake z ^ 2)⁻¹)) ≤
        ENNReal.ofReal (C' / wake y) :=
  ⟨24 * C, by positivity, setLIntegral_kappa_mul_inv_wake_sq_le hC hnear hfar⟩

end Finn.Bilinear
