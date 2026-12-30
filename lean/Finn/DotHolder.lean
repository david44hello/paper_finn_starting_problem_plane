-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Weak
public import Finn.WindowDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DotHolder

theorem dot_le {u v : Field} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : eLpNorm u 4 volume ≤ ENNReal.ofReal A)
    (hv : eLpNorm v (4/3) volume ≤ ENNReal.ofReal B) :
    |Weak.dot u v| ≤ A * B := by
  have hrp : Real.HolderConjugate 4 (4/3) := by
    constructor <;> norm_num
  have hr : ENNReal.ofReal (4 : ℝ) = 4 := by
    norm_num
  have hp : ENNReal.ofReal (4/3 : ℝ) = 4/3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hdx : dx univ = volume := by
    simp [dx]
  have hu' : eLpNorm u 4 volume < ⊤ :=
    hu.trans_lt ENNReal.ofReal_lt_top
  have hv' : eLpNorm v (4/3) volume < ⊤ :=
    hv.trans_lt ENNReal.ofReal_lt_top
  have hmem : MemLp u 4 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4 : ℝ≥0∞) ≠ 0)]
    exact hu'
  have hpair : pairing univ u v = Weak.dot u v := by
    rw [pairing, hdx, Weak.dot]
  have h := Window.pairing_le (Ω := univ) (f := u) (g := v) hrp
    (by rw [hr, hdx]; exact hmem)
    (by rw [hp, hdx]; exact hv')
  rw [hpair, hr, hp, hdx] at h
  have hcoe (x : ℝ≥0) : ENNReal.ofReal (x : ℝ) = (x : ℝ≥0∞) := by
    simp
  have hnorm : ENNReal.ofReal ‖Weak.dot u v‖ = ‖Weak.dot u v‖ₑ :=
    hcoe ‖Weak.dot u v‖₊
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB)).mp
  rw [← Real.norm_eq_abs, hnorm, ENNReal.ofReal_mul hA]
  exact h.trans (mul_le_mul hu hv (by positivity) (by positivity))

end Finn.DotHolder
