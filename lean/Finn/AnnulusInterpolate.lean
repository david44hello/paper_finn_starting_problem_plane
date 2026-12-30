-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusInputs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Annulus

/-! On a uniformly L⁸-bounded family finite L¹ approximations suffice
for L⁶ precompactness. All powers below are nonnegative. -/

variable {μ : Measure Plane} {f : Field} {A B : ℝ≥0∞}

def interpolant (A B : ℝ≥0∞) :=
  (A ^ (2/7 : ℝ) * (B ^ (8 : ℝ)) ^ (5/7 : ℝ)) ^ (1/6 : ℝ)

theorem interpolate (hm : AEStronglyMeasurable f μ)
    (h₁ : eLpNorm f 1 μ ≤ A) (h₈ : eLpNorm f 8 μ ≤ B) :
    eLpNorm f 6 μ ≤ interpolant A B := by
  have hh : Real.HolderConjugate (7/2) (7/5) := by constructor <;> norm_num
  have he (x : ℝ≥0∞) : x ^ (6 : ℝ) = x ^ (2/7 : ℝ) * x ^ (40/7 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2/7)
      (by norm_num : (0 : ℝ) ≤ 40/7)]
    norm_num
  have ha := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hh
    (hm.eNorm.pow_const (2/7 : ℝ)) (hm.eNorm.pow_const (40/7 : ℝ))
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, show (2/7 : ℝ) * (7/2) = 1 by norm_num,
    show (40/7 : ℝ) * (7/5) = 8 by norm_num, ENNReal.rpow_one, ← he,
    show (1 : ℝ)/(7/2) = 2/7 by norm_num, show (1 : ℝ)/(7/5) = 5/7 by norm_num] at ha
  have h := eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (8 : ℝ≥0) ≠ 0) hm
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h
  rw [← h, ← eLpNorm_one_eq_lintegral_eNorm hm] at ha
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by finiteness) hm,
    ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow (ha.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow h₁ (by norm_num))
    (ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow h₈ (by norm_num)) (by norm_num)))) (by norm_num)

theorem small_l1 (hB : B < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ≥0∞, 0 < η ∧ interpolant η B < ENNReal.ofReal ε := by
  have hc : (B ^ (8 : ℝ)) ^ (5/7 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB.ne).ne
  have h₀ : Tendsto (fun a : ℝ≥0∞ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (ENNReal.Tendsto.mul_const (h₀.ennrpow_const (2/7 : ℝ))
    (Or.inr hc.ne)).ennrpow_const (1/6 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul,
    ENNReal.zero_rpow_of_pos (by norm_num)] at h
  exact (eventually_mem_nhdsWithin.and (h.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists

end Finn.Annulus
