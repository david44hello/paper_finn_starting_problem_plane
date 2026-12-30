-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.TimeScale

theorem scale_factor {a τ : ℝ} (ha : 0 < a) (ht : 0 < τ)
    (q : ℝ) (hq : 1 < q) (r : ℝ≥0∞) (j : ℝ) (C : ℝ) (hC : 0 ≤ C) :
    ENNReal.ofReal (C * decay (τ/a^2) q r (j/2)) *
      ENNReal.ofReal (a ^ (-2 * ((ENNReal.ofReal q)⁻¹).toReal)) =
    ENNReal.ofReal (a ^ (j - 2 * (r⁻¹).toReal)) * ENNReal.ofReal (C * decay τ q r (j/2)) := by
  have hq0 : 0 ≤ q := le_trans zero_le_one hq.le
  have hqinv : ((ENNReal.ofReal q)⁻¹).toReal = q⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0]
  rw [hqinv]
  unfold decay
  set x : ℝ := -(j / 2 + 1 / q - (r⁻¹).toReal) with hx
  have he : -2 * q⁻¹ = (j - 2 * (r⁻¹).toReal) + 2 * x := by
    rw [hx, one_div]
    ring
  have hd : (a ^ 2) ^ x = a ^ ((2 : ℝ) * x) := by
    rw [Real.rpow_mul ha.le, Real.rpow_two]
  have hpos : 0 < a ^ ((2 : ℝ) * x) :=
    Real.rpow_pos_of_pos ha _
  have hnonneg : 0 ≤ C * (τ / a ^ 2) ^ x :=
    mul_nonneg hC (Real.rpow_nonneg (div_nonneg ht.le (sq_nonneg a)) _)
  rw [← ENNReal.ofReal_mul hnonneg,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le (j - 2 * (r⁻¹).toReal))]
  apply congrArg ENNReal.ofReal
  rw [Real.div_rpow ht.le (sq_nonneg a), hd, he, Real.rpow_add ha]
  rw [mul_mul_mul_comm, div_mul_cancel₀ _ hpos.ne', mul_comm C, mul_assoc]

end Finn.TimeScale
