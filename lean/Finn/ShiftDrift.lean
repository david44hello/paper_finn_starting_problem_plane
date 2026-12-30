-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields
public import Finn.Shift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Finn.ShiftDrift

variable {h : ℝ → ℝ} {b s t : ℝ}

/-- A measurable speed in the unit interval has a well-defined displacement
on every bounded time interval. -/
theorem intervalIntegrable (hm : Measurable h) (hr : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (s t : ℝ) : IntervalIntegrable h volume s t := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hr x).1] using (hr x).2

/-- Only the portion of the unit window in the time interval contributes
to the lost displacement. This also covers a start at a translated time. -/
theorem deficit_on (hm : Measurable h) (hr : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Ioc s t, x ∉ Icc b (b + 1) → h x = 1) (hst : s < t) :
    0 ≤ (t - s) - (∫ x in s..t, h x) ∧
      (t - s) - (∫ x in s..t, h x) ≤ min 1 (t - s) := by
  have hi := intervalIntegrable hm hr s t
  have heq : (t - s) - (∫ x in s..t, h x) = ∫ x in Ioc s t, 1 - h x := by
    rw [← intervalIntegral.integral_of_le hst.le,
      intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [heq]
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun x _ => sub_nonneg.mpr (hr x).2), ?_⟩
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc s t) := integrableOn_const
  have hd : IntegrableOn (fun x => 1 - h x) (Ioc s t) :=
    hc.sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp hi)
  calc
    _ ≤ ∫ x in Ioc s t, (Icc b (b + 1)).indicator (fun _ => (1 : ℝ)) x := by
      refine setIntegral_mono_on hd (hc.indicator measurableSet_Icc) measurableSet_Ioc ?_
      intro x hx
      by_cases hx' : x ∈ Icc b (b + 1)
      · rw [indicator_of_mem hx']
        exact sub_le_self _ (hr x).1
      · rw [indicator_of_notMem hx', hone x hx hx', sub_self]
    _ = volume.real (Ioc s t ∩ Icc b (b + 1)) := by
      rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ min 1 (t - s) := by
      refine le_min ((measureReal_mono inter_subset_right).trans ?_)
        ((measureReal_mono inter_subset_left).trans ?_)
      · simp [Real.volume_real_Icc]
      · exact (Real.volume_real_Ioc_of_le hst.le).le

/-- A unit window of variable speed, including the all-time convention
of the finite energy section. -/
theorem deficit (hm : Measurable h) (hr : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ∉ Icc b (b + 1) → h x = 1) (hst : s < t) :
    0 ≤ (t - s) - (∫ x in s..t, h x) ∧
      (t - s) - (∫ x in s..t, h x) ≤ min 1 (t - s) :=
  deficit_on hm hr (fun x _ => hone x) hst

theorem start_range (hh : Start h) (x : ℝ) : h x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨_, hmono, hzero, hone⟩ := hh
  constructor
  · rcases le_total x 0 with hx | hx
    · exact (hzero x hx).ge
    · exact (hzero 0 le_rfl).ge.trans (hmono hx)
  · rcases le_total x 1 with hx | hx
    · exact (hmono hx).trans (hone 1 le_rfl).le
    · exact (hone x hx).le

/-- For the zero extension in `Start`, the initial integration time must
be nonnegative. -/
theorem deficit_start (hh : Start h) (hs : 0 ≤ s) (hst : s < t) :
    0 ≤ (t - s) - (∫ x in s..t, h x) ∧
      (t - s) - (∫ x in s..t, h x) ≤ min 1 (t - s) := by
  refine deficit_on (b := 0) hh.1.measurable (start_range hh) ?_ hst
  intro x hx hx'
  apply hh.2.2.2 x
  exact le_of_not_ge fun hx₁ => hx' ⟨hs.trans hx.1.le, by simpa using hx₁⟩

/-! ## The displacement in (7) -/

/-- The primitive based at zero is also defined for the measurable speed
used in the finite energy section, which can jump at zero. -/
def primitive (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, h x

theorem primitive_sub (hm : Measurable h) (hr : ∀ x, h x ∈ Icc (0 : ℝ) 1) (s t : ℝ) :
    primitive h t - primitive h s = ∫ x in s..t, h x :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable hm hr 0 t) (intervalIntegrable hm hr 0 s)

theorem shift_of_deficit {D : ℝ} (hst : s < t)
    (hd : 0 ≤ (t - s) - D ∧ (t - s) - D ≤ min 1 (t - s)) (y : Plane) :
    (1 / 2 : ℝ) * bracket y (t - s) ≤ radius (y - (D, 0)) + Real.sqrt (t - s) := by
  simpa only [bracket, add_sub_cancel_right] using
    shift_bound y (t - s) D (sub_pos.mpr hst) hd.1 hd.2

/-- Equation (7) with the actual interval displacement, for all real times. -/
theorem shift (hm : Measurable h) (hr : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ∉ Icc b (b + 1) → h x = 1) (hst : s < t) (y : Plane) :
    (1 / 2 : ℝ) * bracket y (t - s) ≤
      radius (y - ((∫ x in s..t, h x), 0)) + Real.sqrt (t - s) :=
  shift_of_deficit hst (deficit hm hr hone hst) y

theorem shift_primitive (hm : Measurable h) (hr : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ∉ Icc b (b + 1) → h x = 1) (hst : s < t) (y : Plane) :
    (1 / 2 : ℝ) * bracket y (t - s) ≤
      radius (y - (primitive h t - primitive h s, 0)) + Real.sqrt (t - s) := by
  rw [primitive_sub hm hr]
  exact shift hm hr hone hst y

theorem shift_start (hh : Start h) (hs : 0 ≤ s) (hst : s < t) (y : Plane) :
    (1 / 2 : ℝ) * bracket y (t - s) ≤
      radius (y - ((∫ x in s..t, h x), 0)) + Real.sqrt (t - s) :=
  shift_of_deficit hst (deficit_start hh hs hst) y

/-- Equation (7) with any classical primitive `H` of a starting speed. -/
theorem shift_start_primitive (hh : Start h) {H : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (h x) x) (hs : 0 ≤ s) (hst : s < t) (y : Plane) :
    (1 / 2 : ℝ) * bracket y (t - s) ≤
      radius (y - (H t - H s, 0)) + Real.sqrt (t - s) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hH x)
    (hh.1.intervalIntegrable s t)]
  exact shift_start hh hs hst y

/-- The convention just before Lemma 8. The value at zero is unchanged. -/
def extendOne (h : ℝ → ℝ) (x : ℝ) : ℝ := if x < 0 then 1 else h x

theorem extendOne_measurable (hm : Measurable h) : Measurable (extendOne h) :=
  Measurable.ite measurableSet_Iio measurable_const hm

theorem extendOne_range (hh : Start h) (x : ℝ) : extendOne h x ∈ Icc (0 : ℝ) 1 := by
  unfold extendOne
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact start_range hh x

theorem extendOne_outside (hh : Start h) (x : ℝ) (hx : x ∉ Icc 0 (0 + 1)) :
    extendOne h x = 1 := by
  unfold extendOne
  split
  · rfl
  · next hx₀ =>
      apply hh.2.2.2 x
      exact le_of_not_ge fun hx₁ => hx ⟨le_of_not_gt hx₀, by simpa using hx₁⟩

/-- The finite energy convention gives (7) even across time zero. -/
theorem shift_extendOne (hh : Start h) (hst : s < t) (y : Plane) :
    (1 / 2 : ℝ) * bracket y (t - s) ≤
      radius (y - ((∫ x in s..t, extendOne h x), 0)) + Real.sqrt (t - s) :=
  shift (extendOne_measurable hh.1.measurable) (extendOne_range hh) (extendOne_outside hh) hst y

/-! ## Kernel comparison -/

/-- Raising the reciprocal in (7) to power `n` costs a factor `2 ^ n`.
Positive elapsed time keeps both denominators strictly positive. -/
theorem inv_pow_le_of_shift {τ A : ℝ} {y : Plane} (hτ : 0 < τ)
    (hA : (1 / 2 : ℝ) * bracket y τ ≤ A) (n : ℕ) :
    (A ^ n)⁻¹ ≤ 2 ^ n * (bracket y τ ^ n)⁻¹ := by
  have hb : 0 < bracket y τ :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hτ)
  have hp : 0 < (1 / 2 : ℝ) * bracket y τ := by positivity
  calc
    _ ≤ (((1 / 2 : ℝ) * bracket y τ) ^ n)⁻¹ :=
      inv_anti₀ (pow_pos hp _) (pow_le_pow_left₀ hp.le hA _)
    _ = _ := by rw [mul_pow, mul_inv, ← inv_pow, one_div, inv_inv]

/-- The scalar majorant for the gradient kernel in Lemma 8. -/
theorem kernel_le (hm : Measurable h) (hr : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ∉ Icc b (b + 1) → h x = 1) (hst : s < t) (y : Plane) :
    ((radius (y - ((∫ x in s..t, h x), 0)) + Real.sqrt (t - s)) ^ 3)⁻¹ ≤
      8 * (bracket y (t - s) ^ 3)⁻¹ := by
  simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
    inv_pow_le_of_shift (sub_pos.mpr hst) (shift hm hr hone hst y) 3

theorem kernel_le_start (hh : Start h) (hs : 0 ≤ s) (hst : s < t) (y : Plane) :
    ((radius (y - ((∫ x in s..t, h x), 0)) + Real.sqrt (t - s)) ^ 3)⁻¹ ≤
      8 * (bracket y (t - s) ^ 3)⁻¹ := by
  simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
    inv_pow_le_of_shift (sub_pos.mpr hst) (shift_start hh hs hst y) 3

theorem kernel_le_extendOne (hh : Start h) (hst : s < t) (y : Plane) :
    ((radius (y - ((∫ x in s..t, extendOne h x), 0)) + Real.sqrt (t - s)) ^ 3)⁻¹ ≤
      8 * (bracket y (t - s) ^ 3)⁻¹ :=
  kernel_le (extendOne_measurable hh.1.measurable) (extendOne_range hh) (extendOne_outside hh)
    hst y

variable {E : Type*} [NormedAddCommGroup E] {K : ℝ → Plane → E} {C : ℝ}

/-- Transfer the unshifted gradient kernel estimate to the moving frame.
The only kernel input is the bound for the heat flow without drift. -/
theorem norm_kernel_le (hm : Measurable h) (hr : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ∉ Icc b (b + 1) → h x = 1) (hC : 0 ≤ C)
    (hK : ∀ τ > 0, ∀ z, ‖K τ z‖ ≤ C * ((radius z + Real.sqrt τ) ^ 3)⁻¹)
    (hst : s < t) (y : Plane) :
    ‖K (t - s) (y - ((∫ x in s..t, h x), 0))‖ ≤ 8 * C * (bracket y (t - s) ^ 3)⁻¹ := by
  refine (hK _ (sub_pos.mpr hst) _).trans ?_
  rw [mul_comm 8 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_le hm hr hone hst y) hC

/-- The pointwise comparison used in Lemma 8, with `H` based at zero for
the speed extended by one. -/
theorem eNorm_kernel_le_extendOne (hh : Start h) (hC : 0 ≤ C)
    (hK : ∀ τ > 0, ∀ z, ‖K τ z‖ ≤ C * ((radius z + Real.sqrt τ) ^ 3)⁻¹)
    (hst : s < t) (y : Plane) :
    ‖K (t - s) (y - (primitive (extendOne h) t - primitive (extendOne h) s, 0))‖ₑ ≤
      ENNReal.ofReal (8 * C) * ENNReal.ofReal ((bracket y (t - s) ^ 3)⁻¹) := by
  have hm := extendOne_measurable hh.1.measurable
  have hr := extendOne_range hh
  rw [primitive_sub hm hr, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (norm_kernel_le hm hr (extendOne_outside hh) hC hK hst y)

/-- The pointwise comparison passes through the full time-space convolution
against a nonnegative source, without assuming either integral is finite. -/
theorem lintegral_kernel_le_extendOne (hh : Start h) (hC : 0 ≤ C)
    (hK : ∀ τ > 0, ∀ z, ‖K τ z‖ ≤ C * ((radius z + Real.sqrt τ) ^ 3)⁻¹)
    (F : ℝ → Plane → ℝ≥0∞) (t : ℝ) (y : Plane) :
    (∫⁻ s in Iio t, ∫⁻ z : Plane,
      ‖K (t - s) (y - z - (primitive (extendOne h) t - primitive (extendOne h) s, 0))‖ₑ *
        F s z) ≤
      ENNReal.ofReal (8 * C) * ∫⁻ s in Iio t, ∫⁻ z : Plane,
        ENNReal.ofReal ((bracket (y - z) (t - s) ^ 3)⁻¹) * F s z := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Iio fun s hs => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (eNorm_kernel_le_extendOne hh hC hK (mem_Iio.mp hs) (y - z)) _

end Finn.ShiftDrift
