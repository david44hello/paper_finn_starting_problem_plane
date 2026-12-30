-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Weak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.LiftSize

open scoped ContDiff

private theorem regular_Dx {u : Field} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) (i : Fin 2) :
    ContDiff ℝ ∞ (Dx i u) ∧ HasCompactSupport (Dx i u) := by
  change ContDiff ℝ ∞ (fun y => fderiv ℝ u y (axis i)) ∧
    HasCompactSupport (fun y => fderiv ℝ u y (axis i))
  constructor
  · have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
    exact hd.clm_apply contDiff_const
  · apply HasCompactSupport.fderiv_apply
    exact hs

private theorem regular_four {u : Field} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : MemLp u 4 volume := by
  exact hu.continuous.memLp_of_hasCompactSupport hs

private theorem lap_four {E : Field} (hE : Lift E) :
    MemLp (lap E) 4 volume := by
  have hsecond (i : Fin 2) : MemLp (Dx i (Dx i E)) 4 volume := by
    obtain ⟨hd, hs⟩ := regular_Dx hE.1 hE.2.1 i
    obtain ⟨hdd, hss⟩ := regular_Dx hd hs i
    exact regular_four hdd hss
  have heq : lap E = Dx 0 (Dx 0 E) + Dx 1 (Dx 1 E) := by
    funext y
    simp [lap, Fin.sum_univ_two]
  rw [heq]
  exact (hsecond 0).add (hsecond 1)

private theorem mul_unit {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : a * b ∈ Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg ha.1 hb.1,
    (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

private theorem smul_four_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (u : Field) : eLpNorm (c • u) 4 volume ≤ eLpNorm u 4 volume := by
  have hc₁ : ‖c‖₊ ≤ 1 := by
    change ‖c‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg hc.1]
    exact hc.2
  have hc₂ : ‖c‖ₑ ≤ 1 := by
    change (‖c‖₊ : ℝ≥0∞) ≤ 1
    exact_mod_cast hc₁
  rw [eLpNorm_const_smul]
  calc
    ‖c‖ₑ * eLpNorm u 4 volume ≤ 1 * eLpNorm u 4 volume :=
      mul_le_mul_of_nonneg_right hc₂ bot_le
    _ = eLpNorm u 4 volume := one_mul _

theorem source_four {E : Field} (hE : Lift E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Trajectory, P.Admissible → P.lam ∈ Icc (0:ℝ) 1 →
      ∀ r : ℝ, eLpNorm (Weak.source P E r) 4 volume ≤ ENNReal.ofReal C ∧
        eLpNorm (P.lam • E) 4 volume ≤ ENNReal.ofReal C := by
  have hmE : MemLp E 4 volume := regular_four hE.1 hE.2.1
  obtain ⟨hd, hs⟩ := regular_Dx hE.1 hE.2.1 0
  have hmD : MemLp (Dx 0 E) 4 volume := regular_four hd hs
  have hmL : MemLp (lap E) 4 volume := lap_four hE
  let B := eLpNorm (Dx 0 E) 4 volume + eLpNorm (lap E) 4 volume
  let C := B + eLpNorm E 4 volume
  have hB : B ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨hmD.eLpNorm_lt_top.ne, hmL.eLpNorm_lt_top.ne⟩
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨hB, hmE.eLpNorm_lt_top.ne⟩
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro P hp hlam r
  rw [ENNReal.ofReal_toReal hC]
  have hh : P.h r ∈ Icc (0 : ℝ) 1 := Weak.drive_bounds hp r
  have hh₂ : P.h r ^ 2 ∈ Icc (0 : ℝ) 1 := by
    rw [sq]
    exact mul_unit hh hh
  constructor
  · unfold Weak.source
    calc
      _ ≤ eLpNorm ((P.lam * P.h r ^ 2) • Dx 0 E) 4 volume +
          eLpNorm ((P.lam * P.h r) • lap E) 4 volume := by
            apply eLpNorm_sub_le
            norm_num
      _ ≤ B := add_le_add
        (smul_four_le (mul_unit hlam hh₂) (Dx 0 E))
        (smul_four_le (mul_unit hlam hh) (lap E))
      _ ≤ C := le_add_of_nonneg_right bot_le
  · calc
      _ ≤ eLpNorm E 4 volume := smul_four_le hlam E
      _ ≤ C := le_add_of_nonneg_left bot_le

end Finn.LiftSize
