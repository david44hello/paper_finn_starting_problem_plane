-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Finn.CriticalTime

/-! At the critical exponent the bound for unequal input values requires
a tail estimate as well as the integral up to the cutoff. -/

def near (c : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioc 0 (c ^ 4)).indicator fun d => ENNReal.ofReal (d ^ (-(3/4 : ℝ)))

def tail (c : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi (c ^ 4)).indicator fun d => ENNReal.ofReal (d ^ (-(3/2 : ℝ)))

theorem near_meas (c : ℝ) : Measurable (near c) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

private theorem tail_meas (c : ℝ) : Measurable (tail c) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

theorem near_mass {c : ℝ} (hc : 0 < c) :
    (∫⁻ d, near c d) = ENNReal.ofReal (4 * c) := by
  have h4 := pow_pos hc 4
  have hi : IntegrableOn (fun d : ℝ => d ^ (-(3/4 : ℝ))) (Ioc 0 (c ^ 4)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h4.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 (c ^ 4))] fun d : ℝ => d ^ (-(3/4 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
    exact Real.rpow_nonneg hd.1.le _
  rw [near, lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le h4.le, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), ← Real.rpow_natCast_mul hc.le]
  congr 1
  norm_num
  ring

private theorem tail_mass {c : ℝ} (hc : 0 < c) :
    (∫⁻ d, tail c d) = ENNReal.ofReal (2 / c ^ 2) := by
  have h4 := pow_pos hc 4
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (c ^ 4))] fun d : ℝ => d ^ (-(3/2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
    exact Real.rpow_nonneg (h4.trans hd).le _
  rw [tail, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) h4) hn,
    integral_Ioi_rpow_of_lt (by norm_num) h4, ← Real.rpow_natCast_mul hc.le,
    show (↑(4 : ℕ) * (-(3/2 : ℝ) + 1)) = -↑(2 : ℕ) by norm_num,
    Real.rpow_neg hc.le, Real.rpow_natCast]
  congr 1
  ring

/-- Majorant charged to the larger of the two values. The first term
handles the linear kernel on the whole time window. -/
def weight (a x d : ℝ) : ℝ≥0∞ :=
  near a d * ENNReal.ofReal (x ^ 4) +
  near (a / x) d * ENNReal.ofReal (x ^ 5) +
  tail (a / x) d * ENNReal.ofReal (a ^ 3 * x ^ 2)

theorem weight_meas {α : Type*} [MeasurableSpace α] (a : ℝ) {x d : α → ℝ}
    (hx : Measurable x) (hd : Measurable d) :
    Measurable fun t => weight a (x t) (d t) := by
  have h : Measurable fun t => near (a / x t) (d t) := by
    simp only [near, indicator, mem_Ioc]
    exact Measurable.ite ((measurableSet_lt measurable_const hd).inter
      (measurableSet_le hd (by fun_prop))) (by fun_prop) measurable_const
  have k : Measurable fun t => tail (a / x t) (d t) := by
    simp only [tail, indicator, mem_Ioi]
    exact Measurable.ite (measurableSet_lt (by fun_prop) hd) (by fun_prop) measurable_const
  unfold weight
  exact (((near_meas a).comp hd).mul (by fun_prop) |>.add
    (h.mul (by fun_prop))).add (k.mul (by fun_prop))

theorem weight_mass {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (∫⁻ d, weight a x d) = ENNReal.ofReal (10 * a) * ENNReal.ofReal (x ^ 4) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, weight]
  simp only [weight]
  rw [lintegral_add_right _ (by exact (tail_meas _).mul measurable_const),
    lintegral_add_left (by exact (near_meas _).mul measurable_const),
    lintegral_mul_const _ (near_meas _), lintegral_mul_const _ (near_meas _),
    lintegral_mul_const _ (tail_meas _), near_mass ha, near_mass (div_pos ha h),
    tail_mass (div_pos ha h)]
  simp only [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * a),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * (a / x)),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / (a / x) ^ 2),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 10 * a)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

private theorem young {a d x y z : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hx : 0 ≤ x) (hxz : x ≤ z) :
    d ^ (-(3/4 : ℝ)) * (x ^ 3 * y ^ 2) ≤
      d ^ (-(3/2 : ℝ)) * (a ^ 3 * z ^ 2) + (1 / a ^ 3) * x ^ 4 * y ^ 4 := by
  have hs : d ^ (-(3/2 : ℝ)) = (d ^ (-(3/4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  rw [hs]
  let k := d ^ (-(3/4 : ℝ))
  have hk : 0 < k := Real.rpow_pos_of_pos hd _
  calc
    _ ≤ k ^ 2 * (a ^ 3 * x ^ 2) + (1 / a ^ 3) * x ^ 4 * y ^ 4 := by
      change k * (x ^ 3 * y ^ 2) ≤ _
      field_simp
      nlinarith only [sq_nonneg (k * a ^ 3 * x - x ^ 2 * y ^ 2),
        show 0 ≤ k * a ^ 3 * x ^ 3 * y ^ 2 by positivity]
    _ ≤ _ := by gcongr

/-- The quadratic term is bounded by the fifth power of the larger value
near the diagonal. Beyond the cutoff, Young's inequality produces an
integrable tail and a product of fourth powers. -/
private theorem pair_aux {a d x y z : ℝ} (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a ^ 4)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxz : x ≤ z) (hyz : y ≤ z) :
    ENNReal.ofReal (d ^ (-(3/4 : ℝ))) * ENNReal.ofReal (y + y ^ 2) *
      ENNReal.ofReal (x ^ 3) ≤ weight a z d +
        ENNReal.ofReal (1 / a ^ 3) * ENNReal.ofReal (x ^ 4) * ENNReal.ofReal (y ^ 4) := by
  have hz := hx.trans hxz
  have hk := Real.rpow_nonneg hd.le (-(3/4 : ℝ))
  have h1 : x ^ 3 * y ≤ z ^ 4 := by
    calc
      _ ≤ z ^ 3 * z := by gcongr
      _ = _ := by ring
  have h2 : x ^ 3 * y ^ 2 ≤ z ^ 5 := by
    calc
      _ ≤ z ^ 3 * z ^ 2 := by gcongr
      _ = _ := by ring
  rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (by positivity),
    show d ^ (-(3/4 : ℝ)) * (y + y ^ 2) * x ^ 3 =
      d ^ (-(3/4 : ℝ)) * (x ^ 3 * y) + d ^ (-(3/4 : ℝ)) * (x ^ 3 * y ^ 2) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), weight,
    show near a d = ENNReal.ofReal (d ^ (-(3/4 : ℝ))) from
      indicator_of_mem (show d ∈ Ioc 0 (a ^ 4) from ⟨hd, hda⟩) _,
    ← ENNReal.ofReal_mul hk, add_assoc, add_assoc]
  refine add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 hk)) ?_
  rcases le_or_gt d ((a / z) ^ 4) with h | h
  · refine le_add_right ?_
    rw [near, indicator_of_mem (show d ∈ Ioc 0 ((a / z) ^ 4) from ⟨hd, h⟩),
      ← ENNReal.ofReal_mul hk]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 hk)
  · refine le_add_left ?_
    rw [tail, indicator_of_mem (show d ∈ Ioi ((a / z) ^ 4) from h),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (young ha hd hx hxz)

theorem pair_bound {a d x y : ℝ} (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a ^ 4)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (d ^ (-(3/4 : ℝ))) * ENNReal.ofReal (y + y ^ 2) *
      ENNReal.ofReal (x ^ 3) ≤ weight a x d + weight a y d +
        ENNReal.ofReal (1 / a ^ 3) * ENNReal.ofReal (x ^ 4) * ENNReal.ofReal (y ^ 4) := by
  refine (pair_aux ha hd hda hx hy (le_max_left x y) (le_max_right x y)).trans
    (add_le_add ?_ le_rfl)
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact le_add_self
  · rw [max_eq_left h]
    exact le_self_add

end Finn.CriticalTime
