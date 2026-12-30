-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Hardy

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace Finn.FullSchur

/-- The Schur step of Lemma 8 for extended nonnegative slice norms. -/
theorem extended :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g → (∫⁻ z : ℝ, (g z) ^ 2) < ⊤ →
      (∫⁻ x : ℝ, (∫⁻ z : ℝ, ENNReal.ofReal (Schur.hardyKernel (x, z)) * g z) ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ z : ℝ, (g z) ^ 2 := by
  obtain ⟨C, hC, bound⟩ := Finn.hardy_line
  refine ⟨C, hC, ?_⟩
  intro g hg hg₂
  have hfin : ∀ᵐ z : ℝ, g z < ⊤ := by
    filter_upwards [ae_lt_top (hg.pow_const 2) hg₂.ne] with z hz
    exact (ENNReal.pow_lt_top_iff.mp hz).resolve_right two_ne_zero
  have hline := bound (fun z => (g z).toReal) hg.ennreal_toReal
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  refine le_trans (le_of_eq ?_) (hline.trans_eq ?_)
  · refine lintegral_congr fun x => congrArg (· ^ 2) (lintegral_congr_ae ?_)
    filter_upwards [hfin] with z hz
    rw [ENNReal.ofReal_mul (Schur.hardyKernel_nonneg _), ENNReal.ofReal_toReal hz.ne]
  · refine congrArg (ENNReal.ofReal C * ·) (lintegral_congr_ae ?_)
    filter_upwards [hfin] with z hz
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]

/-- A scaled Schur majorant controls the squared integral of any output.
Only the majorant needs to be measurable, even for an infinite scalar. -/
theorem dominated :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g → (∫⁻ z : ℝ, (g z) ^ 2) < ⊤ →
      ∀ (F : ℝ → ℝ≥0∞) (A : ℝ≥0∞),
        (∀ᵐ x : ℝ, F x ≤ A * ∫⁻ z : ℝ, ENNReal.ofReal (Schur.hardyKernel (x, z)) * g z) →
        (∫⁻ x : ℝ, (F x) ^ 2) ≤ A ^ 2 * ENNReal.ofReal C * ∫⁻ z : ℝ, (g z) ^ 2 := by
  obtain ⟨C, hC, bound⟩ := extended
  refine ⟨C, hC, ?_⟩
  intro g hg hg₂ F A hF
  let H (x : ℝ) := ∫⁻ z : ℝ, ENNReal.ofReal (Schur.hardyKernel (x, z)) * g z
  have hH : Measurable H :=
    (Schur.measurable_hardyKernel.ennreal_ofReal.mul (hg.comp measurable_snd)).lintegral_prod_right'
  calc
    (∫⁻ x : ℝ, (F x) ^ 2) ≤ ∫⁻ x : ℝ, A ^ 2 * (H x) ^ 2 := by
      apply lintegral_mono_ae
      filter_upwards [hF] with x hx
      rw [← mul_pow]
      exact pow_le_pow_left hx 2
    _ = A ^ 2 * ∫⁻ x : ℝ, (H x) ^ 2 := lintegral_const_mul _ (hH.pow_const 2)
    _ ≤ A ^ 2 * ENNReal.ofReal C * ∫⁻ z : ℝ, (g z) ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_right (bound g hg hg₂) _

end Finn.FullSchur
