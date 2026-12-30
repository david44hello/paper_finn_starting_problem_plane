-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestartNorm
public import Finn.WindowVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StepExponent

theorem short_step {Ω : Set Plane} {w : Flow} {s t B M : ℝ} (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hs : eLpNorm (w s) 4 (dx Ω) < ⊤)
    (h :
      eLpNorm (w t) 4 (dx Ω) ≤
      ENNReal.ofReal (B * decay (t-s) (4:ℝ≥0∞).toReal 4 0) * eLpNorm (w s) 4 (dx Ω) +
      (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * decay u (4:ℝ≥0∞).toReal 4 (1/2))) *
        ENNReal.ofReal M +
      (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * decay u ((4:ℝ≥0∞).toReal/2) 4 (1/2))) *
        ENNReal.ofReal (M^2))
    (hl : (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * u ^ (-1/2:ℝ))) ≤ 1/4)
    (hq : (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * u ^ (-3/4:ℝ))) ≤ ENNReal.ofReal (4*B)) :
    (eLpNorm (w t) 4 (dx Ω)).toReal ≤ 4*B*(eLpNorm (w s) 4 (dx Ω)).toReal + M/4 + 4*B*M^2 := by
  have hB0 : 0 ≤ B := by linarith
  have h4B : 0 ≤ 4 * B := by positivity
  have hfour : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hzero (u : ℝ) : decay u (4 : ℝ≥0∞).toReal 4 0 = 1 := by
    simp only [decay, ENNReal.toReal_inv, hfour, zero_add, one_div,
      sub_self, neg_zero, Real.rpow_zero]
  have hlin (u : ℝ) :
      decay u (4 : ℝ≥0∞).toReal 4 (1/2) = u ^ (-1/2 : ℝ) := by
    norm_num [decay, ENNReal.toReal_inv, hfour]
  have hquad (u : ℝ) :
      decay u ((4 : ℝ≥0∞).toReal/2) 4 (1/2) = u ^ (-3/4 : ℝ) := by
    norm_num [decay, ENNReal.toReal_inv, hfour]
  simp only [hzero, mul_one, hlin, hquad] at h
  have hbound :
      eLpNorm (w t) 4 (dx Ω) ≤
        ENNReal.ofReal B * eLpNorm (w s) 4 (dx Ω) +
        (1/4 : ℝ≥0∞) * ENNReal.ofReal M +
        ENNReal.ofReal (4*B) * ENNReal.ofReal (M^2) := by
    exact h.trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (by positivity)))
      (mul_le_mul_of_nonneg_right hq (by positivity)))
  have hf₁ : ENNReal.ofReal B * eLpNorm (w s) 4 (dx Ω) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.ne
  have hfquarter : (1/4 : ℝ≥0∞) ≠ ⊤ := by
    rw [one_div]
    exact ENNReal.inv_ne_top.mpr (by norm_num)
  have hf₂ : (1/4 : ℝ≥0∞) * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.mul_ne_top hfquarter ENNReal.ofReal_ne_top
  have hf₃ : ENNReal.ofReal (4*B) * ENNReal.ofReal (M^2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hf₁₂ :
      ENNReal.ofReal B * eLpNorm (w s) 4 (dx Ω) +
        (1/4 : ℝ≥0∞) * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hf₁, hf₂⟩
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁₂, hf₃⟩) hbound
  have hquarter : (1/4 : ℝ≥0∞).toReal = 1/4 := by
    rw [one_div, ENNReal.toReal_inv, hfour, one_div]
  rw [ENNReal.toReal_add hf₁₂ hf₃, ENNReal.toReal_add hf₁ hf₂] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0,
    ENNReal.toReal_ofReal hM, ENNReal.toReal_ofReal h4B,
    ENNReal.toReal_ofReal (sq_nonneg M), hquarter] at hr
  have hcomp :
      B * (eLpNorm (w s) 4 (dx Ω)).toReal ≤
        4*B * (eLpNorm (w s) 4 (dx Ω)).toReal :=
    mul_le_mul_of_nonneg_right (by linarith only [hB]) ENNReal.toReal_nonneg
  linarith only [hr, hcomp]

end Finn.StepExponent
