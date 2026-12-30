-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.WindowVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.YoungGains

theorem short_gain (B : ℝ) (hB : 1 ≤ B) :
    ∃ δ : ℝ, δ ∈ Ioc 0 1 ∧ ∀ τ ∈ Ioc 0 δ,
      (∫⁻ u in Ioo (0:ℝ) τ, ENNReal.ofReal (B * u ^ (-1/2:ℝ))) ≤ 1/4 ∧
      (∫⁻ u in Ioo (0:ℝ) τ, ENNReal.ofReal (B * u ^ (-3/4:ℝ))) ≤ ENNReal.ofReal (4 * B) := by
  have hBpos : 0 < B := by linarith
  have hx : 0 < 1 / (8 * B) := by positivity
  have hx1 : 1 / (8 * B) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * B)).2
    linarith
  have hδ : (1 / (8 * B)) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  refine ⟨(1 / (8 * B)) ^ 2, ⟨by positivity, hδ⟩, ?_⟩
  rintro τ ⟨ht, hτ⟩
  have hpow (e : ℝ) (he : -1 < e) :
      (∫⁻ u in Ioo (0:ℝ) τ, ENNReal.ofReal (B * u ^ e)) =
        ENNReal.ofReal (B * (τ ^ (e + 1) / (e + 1))) := by
    simp only [ENNReal.ofReal_mul hBpos.le]
    rw [lintegral_const_mul', Window.lintegral_power ht he]
    exact ENNReal.ofReal_ne_top
  constructor
  · have hs : Real.sqrt τ ≤ 1 / (8 * B) := by
      have h := Real.sqrt_le_sqrt hτ
      rw [Real.sqrt_sq hx.le] at h
      exact h
    have hsmall := (le_div_iff₀ (by positivity : 0 < 8 * B)).mp hs
    have hfour : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
      rw [ENNReal.ofReal_div_of_pos] <;> norm_num
    rw [hpow (-1/2) (by norm_num),
      show (-1/2 : ℝ) + 1 = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow, ← hfour]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hsmall]
  · have hquarter : τ ^ (1/4 : ℝ) ≤ 1 := by
      have h := Real.rpow_le_rpow ht.le (hτ.trans hδ)
        (by norm_num : (0 : ℝ) ≤ 1/4)
      rw [Real.one_rpow] at h
      exact h
    rw [hpow (-3/4) (by norm_num),
      show (-3/4 : ℝ) + 1 = 1/4 by norm_num]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_left hquarter hBpos.le]

end Finn.YoungGains
