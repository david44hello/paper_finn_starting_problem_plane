-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ExtensionHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open Adjoint

/-! The homogeneous contribution from the earlier time in Lemma 5.
All bounds are uniform in the translated spatial evaluation point. -/

variable {τ : ℝ}

private theorem heat_sup (ht : 0 < τ) (x : Plane) :
    ‖heatDensity τ x‖ₑ ≤ ENNReal.ofReal τ⁻¹ := by
  rw [Real.eNorm_of_nonneg (heatDensity_nonneg ht _)]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-(radius x ^ 2) / (4*τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hp : 1 ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  unfold heatDensity
  rw [← one_div]
  exact (div_le_div_of_nonneg_right he (by positivity)).trans
    (one_div_le_one_div_of_le ht (le_mul_of_one_le_left ht.le hp))

private theorem density_four_thirds (ht : 0 < τ) :
    eLpNorm (heatDensity τ) (4/3) volume ≤ ENNReal.ofReal (τ ^ (-1/4 : ℝ)) := by
  have hi : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity ht]; exact one_ne_zero)
  have h1 : (∫⁻ x, ‖heatDensity τ x‖ₑ) = 1 := by
    simp_rw [Real.eNorm_of_nonneg (heatDensity_nonneg ht _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (heatDensity_nonneg ht)),
      integral_heatDensity ht, ENNReal.ofReal_one]
  have h (x : Plane) : ‖heatDensity τ x‖ₑ ^ (4/3 : ℝ) ≤
      ENNReal.ofReal τ⁻¹ ^ (1/3 : ℝ) * ‖heatDensity τ x‖ₑ := by
    rw [show (4/3 : ℝ) = 1/3 + 1 by norm_num,
      ENNReal.rpow_add_of_nonneg, ENNReal.rpow_one] <;> norm_num
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (heat_sup ht x) (by norm_num)) _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp)
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)) hi.aestronglyMeasurable,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    show (1 : ℝ) / (4/3) = 3/4 by norm_num]
  refine (ENNReal.rpow_le_rpow (lintegral_mono h) (by norm_num : (0 : ℝ) ≤ 3/4)).trans_eq ?_
  rw [lintegral_const_mul'' _ hi.aestronglyMeasurable.eNorm, h1, mul_one,
    ← ENNReal.rpow_mul, show (1/3 : ℝ) * (3/4) = 1/4 by norm_num,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_neg_eq_inv_rpow,
    show -(1/4 : ℝ) = -1/4 by ring]

/-- No regularity assumption on the earlier velocity beyond its L⁴ bound. -/
theorem heat_four {u : Field} (hu : eLpNorm u 4 volume < ⊤) (ht : 0 < τ) (x : Plane) :
    Integrable (fun z => heatDensity τ (x-z) • u z) ∧
    ‖Extension.heat u τ x‖ₑ ≤ ENNReal.ofReal (τ ^ (-1/4 : ℝ)) * eLpNorm u 4 volume := by
  have : ENNReal.HolderTriple (4/3) 4 1 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  let g := fun z => heatDensity τ (x-z)
  have hg : eLpNorm g (4/3) volume ≤ ENNReal.ofReal (τ ^ (-1/4 : ℝ)) := by
    refine le_trans (le_of_eq ?_) (density_four_thirds ht)
    exact eLpNorm_comp_measurePreserving (continuous_heatDensity τ).aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  have hb := (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 4/3) (q := 4) (φ := g)
    (f := u) (μ := volume) (by norm_num : (0:ℝ≥0∞) < 1)).trans (mul_le_mul_left hg _)
  exact ⟨memLp_one_iff_integrable.mp ((memLp_iff_eLpNorm_of_pos one_pos).mpr
    (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu))),
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans hb)⟩

end Finn.Representation
