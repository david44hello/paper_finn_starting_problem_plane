-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Finn.Minkowski

/-- Minkowski's integral inequality in L², allowing infinite values on either side. -/
theorem integral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (F : α → β → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ y, (∫⁻ x, F x y ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤
      ∫⁻ x, (∫⁻ y, F x y ^ 2 ∂ν) ^ (1 / 2 : ℝ) ∂μ := by
  let N (x : α) := (∫⁻ y, F x y ^ 2 ∂ν) ^ (1 / 2 : ℝ)
  have hN : Measurable N := ((hF.pow_const (2 : ℕ)).lintegral_prod_right' (ν := ν)).pow_const _
  -- Expand the square using two independent copies of μ, then apply Tonelli.
  let G (y : β) (p : α × α) := F p.1 y * F p.2 y
  have hG : Measurable (Function.uncurry G) :=
    (hF.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (hF.comp (measurable_snd.snd.prodMk measurable_fst))
  change (∫⁻ y, (∫⁻ x, F x y ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ ∫⁻ x, N x ∂μ
  rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
  calc
    _ = ∫⁻ y, ∫⁻ p, G y p ∂μ.prod μ ∂ν := by
      refine lintegral_congr fun y => ?_
      rw [sq]
      exact (lintegral_prod_mul (hF.of_uncurry_right (y := y)).aemeasurable
        (hF.of_uncurry_right (y := y)).aemeasurable).symm
    _ = ∫⁻ p, ∫⁻ y, G y p ∂ν ∂μ.prod μ := lintegral_lintegral_swap hG.aemeasurable
    _ ≤ ∫⁻ p, N p.1 * N p.2 ∂μ.prod μ := by
      refine lintegral_mono fun p => ?_
      simpa only [G, N, Pi.mul_apply, ENNReal.rpow_two] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
          (hF.of_uncurry_left (x := p.1)).aemeasurable
          (hF.of_uncurry_left (x := p.2)).aemeasurable
    _ = (∫⁻ x, N x ∂μ) ^ 2 := by
      rw [sq, lintegral_prod_mul hN.aemeasurable hN.aemeasurable]

end Finn.Minkowski
