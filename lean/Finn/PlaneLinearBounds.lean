-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Minkowski
public import Finn.RepresentationGamma

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneLinear
open Finn.Representation

/-! Space estimates for positive convolutions. The fourth norm here is
defined even before the finiteness of a convolution is known. -/

def four (f : Plane → ℝ≥0∞) := (∫⁻ y, f y ^ 4) ^ (1/4 : ℝ)

theorem four_mono {f g : Plane → ℝ≥0∞} (h : f ≤ᵐ[volume] g) : four f ≤ four g :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hh => pow_le_pow_left hh 4))
    (by norm_num)

theorem four_pow (f : Plane → ℝ≥0∞) : four f ^ 4 = ∫⁻ y, f y ^ 4 := by
  unfold four
  rw [← ENNReal.rpow_mul_natCast]
  norm_num

theorem four_const_mul (a : ℝ≥0∞) {f : Plane → ℝ≥0∞} (hf : AEMeasurable f volume) :
    four (fun y => a * f y) = a * four f := by
  unfold four
  simp_rw [mul_pow]
  rw [lintegral_const_mul'' _ (hf.pow_const (4 : ℕ)),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
  norm_num

theorem four_eNorm {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    (hf : AEStronglyMeasurable f volume) :
    four (fun y => ‖f y‖ₑ) = eLpNorm f 4 volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  norm_num [four]

private theorem four_sq (f : Plane → ℝ≥0∞) :
    four f ^ 2 = (∫⁻ y, f y ^ 4) ^ (1/2 : ℝ) := by
  rw [four, ← ENNReal.rpow_mul_natCast]
  norm_num

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- Square twice, using the L² integral inequality on the product of
two copies of the parameter space. -/
private theorem four_integral_meas (F : α → Plane → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    four (fun y => ∫⁻ x, F x y ∂μ) ≤ ∫⁻ x, four (F x) ∂μ := by
  let G (p : α × α) (y : Plane) := F p.1 y * F p.2 y
  have hG : Measurable (Function.uncurry G) :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  have hN : Measurable (fun x => four (F x)) :=
    ((hF.pow_const (4 : ℕ)).lintegral_prod_right' (ν := volume)).pow_const _
  have hsq (y : Plane) : (∫⁻ x, F x y ∂μ) ^ 4 =
      (∫⁻ p, G p y ∂μ.prod μ) ^ 2 := by
    have hm := (hF.of_uncurry_right (y := y)).aemeasurable (μ := μ)
    unfold G
    rw [lintegral_prod_mul hm hm, ← sq, ← pow_mul]
  have hrow (p : α × α) :
      (∫⁻ y, G p y ^ 2) ^ (1/2 : ℝ) ≤ four (F p.1) * four (F p.2) := by
    rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2),
      ENNReal.rpow_two, mul_pow, four_sq, four_sq]
    simpa only [G, mul_pow, Pi.mul_apply, ENNReal.rpow_two, ← pow_mul, show 2 * 2 = 4 from rfl]
      using ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        ((hF.of_uncurry_left (x := p.1)).pow_const (2 : ℕ)).aemeasurable
        ((hF.of_uncurry_left (x := p.2)).pow_const (2 : ℕ)).aemeasurable
  have h := (Minkowski.integral_le (μ.prod μ) volume G hG).trans (lintegral_mono hrow)
  rw [lintegral_prod_mul hN.aemeasurable hN.aemeasurable, ← sq] at h
  unfold four
  simp_rw [hsq]
  rw [show (1/4 : ℝ) = (1/2)*(1/2) by norm_num, ENNReal.rpow_mul, one_div,
    ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
  simpa only [one_div, four, show (2 : ℝ)⁻¹ * 2⁻¹ = 4⁻¹ by norm_num] using h

theorem four_integral (F : α → Plane → ℝ≥0∞)
    (hF : AEMeasurable (Function.uncurry F) (μ.prod volume)) :
    four (fun y => ∫⁻ x, F x y ∂μ) ≤ ∫⁻ x, four (F x) ∂μ := by
  let G := Function.curry (hF.mk (Function.uncurry F))
  have he : Function.uncurry F =ᵐ[μ.prod volume] Function.uncurry G := hF.ae_eq_mk
  refine le_trans (four_mono ?_) ((four_integral_meas G hF.measurable_mk).trans
    (lintegral_mono_ae ?_))
  · filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)] with y hy
    exact (lintegral_congr_ae hy).le
  · filter_upwards [Measure.ae_ae_eq_of_ae_eq_uncurry he] with x hx
    exact four_mono (hx.mono fun _ h => h.ge)

/-- L¹ to L⁴ by averaging translates. -/
theorem four_young_one {f k : Plane → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hk : Measurable k) :
    four (fun y => ∫⁻ z, f z * k (y-z)) ≤ (∫⁻ z, f z) * four k := by
  refine (four_integral (μ := volume) (fun z y : Plane => f z * k (y-z))
    (hf.comp_fst.mul (hk.comp (measurable_snd.sub measurable_fst)).aemeasurable)).trans_eq ?_
  rw [← lintegral_mul_const'' _ hf]
  apply lintegral_congr
  intro z
  have hm : Measurable (fun y => k (y-z)) := hk.comp (measurable_id.sub measurable_const)
  rw [four_const_mul _ hm.aemeasurable]
  unfold four
  rw [lintegral_sub_right_eq_self (fun x => k x ^ 4) z]

def K (n : ℕ) (τ d : ℝ) (x : Plane) := ENNReal.ofReal (kernel n τ d x)

theorem measurable_K (n : ℕ) (τ d : ℝ) : Measurable (K n τ d) := by
  unfold K kernel radius
  fun_prop

variable {τ : ℝ}

private theorem profile_mass (ht : 0 < τ) :
    (∫⁻ x : Plane, ENNReal.ofReal ((Real.sqrt τ + |x.1| + |x.2|) ^ (-3 : ℝ))) =
      2 * ENNReal.ofReal (τ ^ (-1/2 : ℝ)) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  have hi (s : ℝ) :
      (∫⁻ z : ℝ, ENNReal.ofReal ((Real.sqrt τ + |s| + |z|) ^ (-3 : ℝ))) =
        ENNReal.ofReal ((Real.sqrt τ + |s|) ^ (-2 : ℝ)) := by
    rw [HardyTime.lintegral_add_abs_rpow (by positivity) (by norm_num),
      show (-3 : ℝ) + 1 = -2 by norm_num]
    congr 1
    ring
  simp only [hi]
  rw [HardyTime.lintegral_add_abs_rpow (by positivity) (by norm_num),
    Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, show (1/2 : ℝ) * (-2+1) = -1/2 by norm_num,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The whole-plane L¹ norm of the cubic majorant, independent of drift. -/
theorem mass_three (ht : 0 < τ) (d : ℝ) :
    (∫⁻ x, K 3 τ d x) ≤ 16 * ENNReal.ofReal (τ ^ (-1/2 : ℝ)) := by
  let P (w : Plane) := ENNReal.ofReal ((Real.sqrt τ + |w.1| + |w.2|) ^ (-3 : ℝ))
  have hp (w : Plane) : ENNReal.ofReal (((radius w + Real.sqrt τ)^3)⁻¹) ≤ 8 * P w := by
    have hr : 0 ≤ radius w := Real.sqrt_nonneg _
    have hx : |w.1| ≤ radius w := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hz : |w.2| ≤ radius w := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hs : Real.sqrt τ + |w.1| + |w.2| ≤ 2 * (radius w + Real.sqrt τ) := by
      linarith [Real.sqrt_nonneg τ]
    unfold P
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat,
      show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (8 : ℝ) = 2^3 by norm_num, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hs _
  refine (lintegral_mono (fun x : Plane => hp (x - (d,0)))).trans_eq ?_
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_sub_right_eq_self P (d,0)]
  unfold P
  rw [profile_mass ht, ← mul_assoc]
  norm_num

theorem four_two (ht : 0 < τ) (d : ℝ) :
    four (K 2 τ d) ≤ 16 ^ (1/4 : ℝ) * ENNReal.ofReal (τ ^ (-3/4 : ℝ)) := by
  have hh (w : Plane) : K 2 τ d w ^ 4 ≤ ENNReal.ofReal (τ ^ (-5/2 : ℝ)) * K 3 τ d w := by
    have h : 0 ≤ radius (w - (d,0)) := Real.sqrt_nonneg _
    unfold K kernel
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (-5/2 : ℝ) = -((1/2) * (5:ℕ)) by norm_num, Real.rpow_neg ht.le,
      Real.rpow_mul_natCast ht.le, ← Real.sqrt_eq_rpow, inv_pow, ← pow_mul, ← mul_inv]
    apply inv_anti₀ (by positivity)
    rw [show 2 * 4 = 5 + 3 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left h) _) (by positivity)
  unfold four
  refine (ENNReal.rpow_le_rpow (lintegral_mono hh) (by norm_num : (0 : ℝ) ≤ 1/4)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right (mass_three ht d) _)
    (by norm_num : (0 : ℝ) ≤ 1/4)).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_mul ht.le, show (-5/2 + -1/2 : ℝ) * (1/4) = -3/4 by norm_num]

private theorem cube_row {k f : Plane → ℝ≥0∞}
    (hk : Measurable k) (hf : AEMeasurable f volume) :
    (∫⁻ z, k z * f z) ^ 3 ≤ (∫⁻ z, k z * f z ^ 3) * (∫⁻ z, k z) ^ 2 := by
  have h := ENNReal.lintegral_mul_norm_pow_le
    (hk.aemeasurable.mul (hf.pow_const (3 : ℕ))) hk.aemeasurable
    (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num)
  have he (a b : ℝ≥0∞) :
      (a * b ^ 3) ^ (1/3 : ℝ) * a ^ (2/3 : ℝ) = a * b := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul,
      mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp only [Pi.mul_apply, he] at h
  refine (pow_le_pow_left h 3).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
  norm_num

/-- Interpolate the uniform row estimate with the L³ convolution estimate.
The proof works with positive integrands, including infinite values. -/
theorem four_young_three {k f : Plane → ℝ≥0∞} {B : ℝ≥0∞}
    (hk : Measurable k) (hf : AEMeasurable f volume)
    (hb : ∀ y, (∫⁻ z, k (y-z) * f z) ≤ B) :
    four (fun y => ∫⁻ z, k (y-z) * f z) ^ 4 ≤
      B * ((∫⁻ z, k z) ^ 3 * ∫⁻ z, f z ^ 3) := by
  let H (y z : Plane) := k (y-z) * f z ^ 3
  have hm : AEMeasurable (Function.uncurry H) (volume.prod volume) :=
    (hk.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul
      (hf.comp_snd.pow_const (3 : ℕ))
  have h (y : Plane) : (∫⁻ z, k (y-z) * f z) ^ 4 ≤ B * ((∫⁻ z, H y z) * (∫⁻ z, k z) ^ 2) := by
    have hk' : Measurable (fun z => k (y-z)) := hk.comp (measurable_const.sub measurable_id)
    have hrow := cube_row hk' hf
    rw [lintegral_sub_left_eq_self k y] at hrow
    rw [show 4 = 3 + 1 from rfl, pow_succ']
    exact mul_le_mul' (hb y) hrow
  rw [four_pow]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_const_mul'' _ (hm.lintegral_prod_right.mul_const _),
    lintegral_mul_const'' _ hm.lintegral_prod_right, lintegral_lintegral_swap hm]
  have hz (z : Plane) : (∫⁻ y, H y z) = (∫⁻ x, k x) * f z ^ 3 := by
    have hm' : Measurable (fun y => k (y-z)) := hk.comp (measurable_id.sub measurable_const)
    unfold H
    rw [lintegral_mul_const _ hm', lintegral_sub_right_eq_self k z]
  simp_rw [hz]
  rw [lintegral_const_mul'' _ (hf.pow_const (3 : ℕ))]
  ring

theorem four_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    (hf : AEStronglyMeasurable f volume) (ht : 0 < τ) (d : ℝ) :
    four (fun y => ∫⁻ z, K 3 τ d (y-z) * ‖f z‖ₑ) ≤
      (8 * 16 ^ 3 : ℝ≥0∞) ^ (1/4 : ℝ) * ENNReal.ofReal (τ ^ (-7/12 : ℝ)) *
        eLpNorm f 3 volume := by
  have : ENNReal.HolderTriple (3/2) 3 1 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hb (y : Plane) : (∫⁻ z, K 3 τ d (y-z) * ‖f z‖ₑ) ≤
      8 * ENNReal.ofReal (τ ^ (-5/6 : ℝ)) * eLpNorm f 3 volume := by
    have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 3/2) (q := 3)
      (φ := fun z => kernel 3 τ d (y-z)) (f := f) (μ := volume) (by norm_num : (0:ℝ≥0∞) < 1)
    refine le_trans ?_ ((lintegral_eNorm_le_eLpNorm_one.trans hh).trans
      (mul_le_mul_left (kernel_small ht d y) _))
    refine lintegral_mono fun z => ?_
    change _ ≤ ‖kernel 3 τ d (y-z) • f z‖ₑ
    rw [eNorm_smul, Real.eNorm_of_nonneg (kernel_nonneg _ _ _ _)]
    exact le_rfl
  have h3 : (∫⁻ z, ‖f z‖ₑ ^ 3) = eLpNorm f 3 volume ^ 3 := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (3 : ℝ≥0) ≠ 0) hf).symm
  have h := four_young_three (measurable_K 3 τ d) hf.eNorm hb
  rw [four_pow, h3] at h
  have h' := h.trans (mul_le_mul_right
    (mul_le_mul_left (pow_le_pow_left (mass_three ht d) 3) _) _)
  refine (ENNReal.rpow_le_rpow h' (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  have he : ENNReal.ofReal (τ ^ (-5/6 : ℝ)) * ENNReal.ofReal (τ ^ (-1/2 : ℝ)) ^ 3 =
      ENNReal.ofReal (τ ^ (-7/3 : ℝ)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    norm_num
  rw [show 8 * ENNReal.ofReal (τ ^ (-5/6 : ℝ)) * eLpNorm f 3 volume *
      ((16 * ENNReal.ofReal (τ ^ (-1/2 : ℝ))) ^ 3 * eLpNorm f 3 volume ^ 3) =
      (8 * 16 ^ 3) * (ENNReal.ofReal (τ ^ (-5/6 : ℝ)) * ENNReal.ofReal (τ ^ (-1/2 : ℝ)) ^ 3) *
        eLpNorm f 3 volume ^ 4 by ring, he, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul ht.le]
  norm_num

end Finn.PlaneLinear
