-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.WakeMass
public import Finn.Bilinear

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-- Lemma 4(3), with a numerical constant and no assumed integral estimates. -/
theorem kernel_convolution (y : Plane) (hy : 2 ≤ radius y) :
    (∫⁻ z : Plane in {z | 2 ≤ radius z},
      ENNReal.ofReal (kappa (y-z) * (wake z ^ 2)⁻¹)) ≤
        ENNReal.ofReal (1536 / wake y) := by
  have hnear : ∀ r : ℝ, 0 < r →
      (∫⁻ z : Plane in {z | wake z < r}, ENNReal.ofReal ((wake z ^ 2)⁻¹)) ≤
        ENNReal.ofReal (64 * r) := by
    intro r hr
    exact (WakeMass.lintegral_wake_inv_sq_lt hr).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have h := Bilinear.setLIntegral_kappa_mul_inv_wake_sq_le
    (by norm_num : (0 : ℝ) < 64) hnear
    (fun _ hr => WakeMass.lintegral_wake_inv_four_ge hr) y hy
  norm_num at h
  exact h

end Finn
