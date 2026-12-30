-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

theorem ancient_zero (v : ℕ → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (h : ∀ k : ℝ, 1 ≤ k → ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, |v n| ≤ C*k^(-1/4 : ℝ) + err n) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow : Tendsto (fun k : ℝ => k ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have hsmall : Tendsto (fun k : ℝ => C * k ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero] using hpow.const_mul C
  have hk' : ∀ᶠ k : ℝ in atTop, C * k ^ (-1 / 4 : ℝ) < ε / 2 :=
    hsmall.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨k, hk, hkε⟩ := ((eventually_ge_atTop (1 : ℝ)).and hk').exists
  obtain ⟨err, herr, hbound⟩ := h k hk
  have herr' : ∀ᶠ n in atTop, err n < ε / 2 :=
    herr.eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [hbound, herr'] with n hn hnε
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt hn ((add_lt_add hkε hnε).trans_eq (add_halves ε))

end Finn
