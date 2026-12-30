-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.WindowVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.GainLarge

theorem gain_large {B : ℝ} (hB : 1 ≤ B) (p q : ℝ≥0∞)
    (hpq : (p = 4 ∧ q = 8) ∨ (p = 8 ∧ q = ⊤)) {τ : ℝ} (hτ : τ ∈ Icc (1/4:ℝ) 1) :
    ENNReal.ofReal (B * decay τ p.toReal q 0) ≤ ENNReal.ofReal (8*B) ∧
    (∫⁻ u in Ioo (0:ℝ) τ, ENNReal.ofReal (B * decay u p.toReal q (1/2))) ≤ ENNReal.ofReal (8*B) ∧
    (∫⁻ u in Ioo (0:ℝ) τ, ENNReal.ofReal (B * decay u (p.toReal/2) q (1/2))) ≤ ENNReal.ofReal (8*B) := by
  have hB₀ : 0 ≤ B := by linarith
  have ht : 0 < τ := by linarith [hτ.1]
  have hpow (e : ℝ) (he : 1/8 ≤ e + 1) : τ ^ (e + 1) ≤ 1 := by
    exact Real.rpow_le_one ht.le hτ.2 (by linarith)
  have hpoint (e : ℝ) (he : 1/8 ≤ e + 1) :
      ENNReal.ofReal (B * τ ^ e) ≤ ENNReal.ofReal (8 * B) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm 8 B]
    apply mul_le_mul_of_nonneg_left _ hB₀
    have h := hpow e he
    rw [Real.rpow_add ht, Real.rpow_one] at h
    linarith [mul_le_mul_of_nonneg_left hτ.1 (Real.rpow_nonneg ht.le e)]
  have hint (e : ℝ) (he : 1/8 ≤ e + 1) :
      (∫⁻ u in Ioo (0:ℝ) τ, ENNReal.ofReal (B * u ^ e)) ≤
        ENNReal.ofReal (8 * B) := by
    have he' : -1 < e := by linarith
    simp only [ENNReal.ofReal_mul hB₀]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Finn.Window.lintegral_power ht he', ← ENNReal.ofReal_mul hB₀]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm 8 B]
    apply mul_le_mul_of_nonneg_left _ hB₀
    apply (div_le_iff₀ (show 0 < e + 1 by linarith)).2
    linarith [hpow e he]
  unfold decay
  refine ⟨hpoint _ ?_, hint _ ?_, hint _ ?_⟩
  all_goals
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [ENNReal.toReal_inv]

end Finn.GainLarge
