-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationInput
public import Finn.HardyTime
public import Finn.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation

/-! The L^(3/2) estimate for the order-three kernel. The short-time
estimate integrates both coordinates on the whole plane. For long times
the only geometric input is a uniform upper bound for the area. -/

def gamma (τ : ℝ) := ENNReal.ofReal (min (τ ^ (-5/6 : ℝ)) (τ ^ (-3/2 : ℝ)))

def areaFactor := volume (Geometry.closedDisk 2) ^ (2/3 : ℝ)

theorem areaFactor_lt : areaFactor < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (Geometry.isCompact_closedDisk 2).measure_lt_top.ne

theorem measurable_gamma : Measurable gamma := by unfold gamma; fun_prop

variable {τ : ℝ}

private def profile (τ : ℝ) (w : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt τ + |w.1| + |w.2|) ^ (-9/2 : ℝ))

private theorem profile_integral (ht : 0 < τ) :
    (∫⁻ w, profile τ w) ≤ ENNReal.ofReal (τ ^ (-5/4 : ℝ)) := by
  have hm : Measurable (profile τ) := by unfold profile; fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hi (x : ℝ) : (∫⁻ z : ℝ, profile τ (x,z)) ≤
      ENNReal.ofReal ((Real.sqrt τ + |x|) ^ (-7/2 : ℝ)) := by
    unfold profile
    simp only
    rw [HardyTime.lintegral_add_abs_rpow (by positivity) (by norm_num),
      show (-9/2 : ℝ) + 1 = -7/2 by norm_num]
    apply ENNReal.ofReal_le_ofReal
    linarith [Real.rpow_nonneg (show 0 ≤ Real.sqrt τ + |x| by positivity) (-7/2 : ℝ)]
  refine (lintegral_mono hi).trans ?_
  rw [HardyTime.lintegral_add_abs_rpow (by positivity) (by norm_num),
    show (-7/2 : ℝ) + 1 = -5/2 by norm_num, Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le, show (1/2 : ℝ) * (-5/2) = -5/4 by norm_num]
  apply ENNReal.ofReal_le_ofReal
  linarith [Real.rpow_nonneg ht.le (-5/4 : ℝ)]

private theorem profile_bound (ht : 0 < τ) (w : Plane) :
    ‖((radius w + Real.sqrt τ) ^ 3)⁻¹‖ₑ ^ (3/2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (9/2 : ℝ)) * profile τ w := by
  have hr : 0 ≤ radius w := Real.sqrt_nonneg _
  have ha : 0 < radius w + Real.sqrt τ := by positivity
  have hb : 0 < Real.sqrt τ + |w.1| + |w.2| := by positivity
  have hx : |w.1| ≤ radius w := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hz : |w.2| ≤ radius w := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have h : Real.sqrt τ + |w.1| + |w.2| ≤ 2 * (radius w + Real.sqrt τ) := by
    linarith [Real.sqrt_nonneg τ]
  rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast_mul ha.le,
    show ((3 : ℕ) : ℝ) * -(3/2) = -9/2 by norm_num, profile,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (-9/2 : ℝ) = -(9/2) by ring, Real.rpow_neg ha.le, Real.rpow_neg hb.le,
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← Real.mul_rpow (by norm_num) ha.le]
  exact Real.rpow_le_rpow hb.le h (by norm_num)

theorem kernel_small (ht : 0 < τ) (d : ℝ) (y : Plane) :
    eLpNorm (fun z => kernel 3 τ d (y-z)) (3/2) volume ≤
      8 * ENNReal.ofReal (τ ^ (-5/6 : ℝ)) := by
  have hm : AEStronglyMeasurable (fun z => kernel 3 τ d (y-z)) volume := by
    apply Measurable.aestronglyMeasurable
    unfold kernel radius
    fun_prop
  have hmp := (volume : Measure Plane).measurePreserving_sub_left (y - (d,0))
  have hp : Measurable (profile τ) := by unfold profile; fun_prop
  have h (z : Plane) : ‖kernel 3 τ d (y-z)‖ₑ ^ (3/2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (9/2 : ℝ)) * profile τ (y - (d,0) - z) := by
    unfold kernel
    rw [sub_right_comm y z]
    exact profile_bound ht _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp)
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)) hm,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num]
  refine (ENNReal.rpow_le_rpow (lintegral_mono h) (by norm_num : (0 : ℝ) ≤ 2/3)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmp.lintegral_comp hp]
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right (profile_integral ht) _)
    (by norm_num : (0 : ℝ) ≤ 2/3)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2/3),
    ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul ht.le,
    show (9/2 : ℝ) * (2/3) = 3 by norm_num, show (-5/4 : ℝ) * (2/3) = -5/6 by norm_num]
  norm_num

theorem kernel_nonneg (n : ℕ) (τ d : ℝ) (w : Plane) : 0 ≤ kernel n τ d w := by
  unfold kernel radius
  positivity

theorem kernel_large (ht : 0 < τ) (d : ℝ) (y : Plane) {Ω : Set Plane}
    (hΩ : volume Ω ≤ volume (Geometry.closedDisk 2)) :
    eLpNorm (fun z => kernel 3 τ d (y-z)) (3/2) (dx Ω) ≤
      areaFactor * ENNReal.ofReal (τ ^ (-3/2 : ℝ)) := by
  have hm : AEStronglyMeasurable (fun z => kernel 3 τ d (y-z)) (dx Ω) := by
    apply Measurable.aestronglyMeasurable
    unfold kernel radius
    fun_prop
  have h (z : Plane) : ‖kernel 3 τ d (y-z)‖ ≤ τ ^ (-3/2 : ℝ) := by
    rw [Real.norm_of_nonneg (kernel_nonneg _ _ _ _), kernel,
      show (-3/2 : ℝ) = -((1/2) * (3:ℕ)) by norm_num, Real.rpow_neg ht.le,
      Real.rpow_mul_natCast ht.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _)) _)
  refine (eLpNorm_le_of_ae_bound hm (ae_of_all _ h)).trans ?_
  rw [dx, Measure.restrict_apply_univ, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofNat, show (3/2 : ℝ)⁻¹ = 2/3 by norm_num]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hΩ (by norm_num : (0 : ℝ) ≤ 2/3)) _

/-- The local time profile, uniform in the displacement and observation
point. In particular Ω may be the intersection with the half-unit ball. -/
theorem kernel_gamma (ht : 0 < τ) (d : ℝ) (y : Plane) {Ω : Set Plane}
    (hΩ : volume Ω ≤ volume (Geometry.closedDisk 2)) :
    eLpNorm (fun z => kernel 3 τ d (y-z)) (3/2) (dx Ω) ≤
      (8 + areaFactor) * gamma τ := by
  unfold gamma
  rcases le_total (τ ^ (-5/6 : ℝ)) (τ ^ (-3/2 : ℝ)) with h | h
  · rw [min_eq_left h]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((kernel_small ht d y).trans (mul_le_mul_left le_self_add _))
  rw [min_eq_right h]
  exact (kernel_large ht d y hΩ).trans (mul_le_mul_left le_add_self _)

/-- The near-diagonal pairing. The inequality works even if the source
norm is infinite or the representative is only a.e. measurable. -/
theorem pair_gamma (ht : 0 < τ) (d : ℝ) (y : Plane) {Ω : Set Plane}
    (hΩ : volume Ω ≤ volume (Geometry.closedDisk 2)) (f : Plane → ℝ) :
    (∫⁻ z, ENNReal.ofReal (kernel 3 τ d (y-z)) * ‖f z‖ₑ ∂dx Ω) ≤
      (8 + areaFactor) * gamma τ * eLpNorm f 3 (dx Ω) := by
  have : ENNReal.HolderTriple (3/2) 3 1 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  let g := fun z => kernel 3 τ d (y-z)
  have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 3/2) (q := 3)
    (φ := g) (f := f) (μ := dx Ω) (by norm_num : (0:ℝ≥0∞) < 1)
  refine le_trans ?_ ((lintegral_eNorm_le_eLpNorm_one.trans hh).trans
    (mul_le_mul_left (kernel_gamma ht d y hΩ) _))
  apply lintegral_mono
  intro z
  change _ ≤ ‖kernel 3 τ d (y-z) * f z‖ₑ
  rw [eNorm_mul, Real.eNorm_of_nonneg (kernel_nonneg _ _ _ _)]

end Finn.Representation
