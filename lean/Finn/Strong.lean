-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

theorem energy_strong {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) (u : H) (d : ℕ → ℝ) (D c : ℝ)
    (henergy : ∀ n, ‖x n‖ ^ 2 + d n = c)
    (hlimit : ‖u‖ ^ 2 + D = c)
    (hweak : ∀ y, Tendsto (fun n => inner ℝ (x n) y) atTop (𝓝 (inner ℝ u y)))
    (hlsc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, D - ε ≤ d n) :
    Tendsto x atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε ^ 2 / 4 := by positivity
  have hinner := Metric.tendsto_nhds.mp (hweak u) (ε ^ 2 / 4) hδ
  filter_upwards [hinner, hlsc (ε ^ 2 / 4) hδ] with n hn hd
  change dist (inner ℝ (x n) u) (inner ℝ u u) < ε ^ 2 / 4 at hn
  rw [Real.dist_eq, real_inner_self_eq_norm_sq] at hn
  have hlow := (abs_lt.mp hn).1
  rw [dist_eq_norm]
  have hs : ‖x n - u‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq_real]
    linarith only [henergy n, hlimit, hd, hlow, hδ]
  by_contra h
  have hle : ε ≤ ‖x n - u‖ := le_of_not_gt h
  linarith only [hs, mul_self_le_mul_self hε.le hle]

end Finn
