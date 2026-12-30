-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Reorder
public import Finn.Majorant

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.KernelSpace

open ShiftDrift

/-- Uniform space-time bound for any output under the positive majorant.
The leading constant depends on the kernel constant only. -/
theorem drift_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ h, Start h → ∀ K : ℝ → Plane → ℝ,
      (∀ τ > 0, ∀ z, ‖K τ z‖ ≤ C * ((radius z + Real.sqrt τ) ^ 3)⁻¹) →
      ∀ F : ℝ → Plane → ℝ≥0∞, Measurable (Function.uncurry F) →
      (∫⁻ t, ∫⁻ y, F t y ^ 2) < ⊤ →
      ∀ V : ℝ → Plane → ℝ≥0∞, Measurable (Function.uncurry V) →
      (∀ t y, V t y ≤ ENNReal.ofReal ((wake y)⁻¹) *
        (∫⁻ s in Iio t, ∫⁻ z : Plane, ‖K (t - s) (y - z -
          (primitive (extendOne h) t - primitive (extendOne h) s, 0))‖ₑ * F s z)) →
      (∫⁻ t, ∫⁻ y, (V t y)^2) ≤ ENNReal.ofReal B * ∫⁻ t, ∫⁻ y, (F t y)^2 := by
  obtain ⟨D,hD,hmajor⟩ := mass_majorant
  refine ⟨(8*C)^2*D+1, by positivity, ?_⟩
  intro h hh K hK F hf hfin V hv hV
  rw [← reorder_mass F hf] at hfin ⊢
  rw [← reorder_mass V hv]
  have hbound (x t y : ℝ) : reorder V (x,t,y) ≤
      ENNReal.ofReal (8*C) * majorant (reorder F) (x,t,y) :=
    (hV t (x,y)).trans (reduce hh hC K hK F hf t x y)
  have h8 : 0 ≤ 8*C := by positivity
  calc
    mass (reorder V) ≤ ENNReal.ofReal (8*C) ^ 2 * mass (majorant (reorder F)) := by
      unfold mass
      have hne : ENNReal.ofReal (8*C) ^ 2 ≠ ⊤ := by finiteness
      rw [← lintegral_const_mul' _ _ hne]
      refine lintegral_mono fun x => ?_
      rw [← lintegral_const_mul' _ _ hne]
      refine lintegral_mono fun t => ?_
      rw [← lintegral_const_mul' _ _ hne]
      refine lintegral_mono fun y => ?_
      rw [← mul_pow]
      exact pow_le_pow_left (hbound x t y) 2
    _ ≤ _ := by
      refine (mul_le_mul_right (hmajor _ (measurable_reorder F hf) hfin) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_pow h8, ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end Finn.KernelSpace
