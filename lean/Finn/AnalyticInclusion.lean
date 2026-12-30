-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnalyticGraph

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialEmbedding


attribute [local instance] fact8
variable {Ω : Set Plane}

variable {H : Heat Ω}

abbrev X (H : Heat Ω) := graph H (3/8)
abbrev Y (H : Heat Ω) := graph H (1/4)

def lower (w : X H) : Y H :=
  ⟨⟨w.val.1,⟨fun t => (t:ℝ)^(1/8:ℝ) • w.val.2 t, by
    exact (continuous_subtypeVal.rpow_const (fun _ => Or.inr (by norm_num))).smul
      w.val.2.continuous⟩⟩, by
    intro t
    change (t:ℝ) ^ (1/8:ℝ) • w.val.2 t = (t:ℝ)^(-(1/4):ℝ) • (H.S t w.val.1 - w.val.1)
    rw [w.property,smul_smul]
    rcases t.property.1.eq_or_lt with h|h
    · rw [← h,Real.zero_rpow (by norm_num : (1/8:ℝ) ≠ 0),zero_mul,
        Real.zero_rpow (by norm_num : (-(1/4):ℝ) ≠ 0)]
    rw [← Real.rpow_add h,show (1/8 + -(3/8):ℝ) = -(1/4) by norm_num]⟩

/-! The base point of `lower w` is that of `w`. Each step has one exponent only: a `rfl` between
`base H (1/4)` and `base H (3/8)` makes the kernel compare the two real numbers without end. -/

theorem base_apply {α : ℝ} (w : graph H α) : base H α w = w.val.1 := rfl

theorem base_mk {α : ℝ} (first : L Ω) (second : C(I, L Ω)) (h : (first, second) ∈ graph H α) :
    base H α ⟨(first, second), h⟩ = first := rfl

theorem base_of_lower (w : X H) : base H (1/4) (lower w) = base H (3/8) w :=
  (base_mk w.val.1 _ _).trans (base_apply w).symm

theorem lower_add (v w : X H) : lower (v + w) = lower v + lower w := by
  apply base_inj (H := H) (α := 1/4)
  rw [map_add, base_of_lower, base_of_lower, base_of_lower, map_add]

theorem lower_smul (c : ℝ) (w : X H) : lower (c • w) = c • lower w := by
  apply base_inj (H := H) (α := 1/4)
  rw [map_smul, base_of_lower, base_of_lower, map_smul]

theorem lower_norm_le (w : X H) : ‖lower w‖ ≤ 1 * ‖w‖ := by
  have first : ‖base H (1/4) (lower w)‖ ≤ ‖w‖ := by
    rw [base_of_lower]
    exact base_le w
  refine (graph_bound (lower w) (by norm_num) first ?_).trans_eq (one_mul _).symm
  intro t ht
  rw [base_of_lower]
  exact (diff_le w ht).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)) (norm_nonneg _))

def lowerLinear (H : Heat Ω) : X H →ₗ[ℝ] Y H where
  toFun := lower
  map_add' := lower_add
  map_smul' := lower_smul

def includeLower (H : Heat Ω) : X H →L[ℝ] Y H :=
  (lowerLinear H).mkContinuous 1 lower_norm_le

theorem includeLower_apply (w : X H) : includeLower H w = lower w := rfl

theorem base_lower (w : X H) : base H (1/4) (includeLower H w) = base H (3/8) w :=
  (congrArg (base H (1/4)) (includeLower_apply w)).trans (base_of_lower w)

theorem include_inj (H : Heat Ω) : Function.Injective (includeLower H) := by
  intro x y h
  apply (base_inj (H := H) (α := 3/8))
  rw [← base_lower x, ← base_lower y,h]

def toInput (H : Heat Ω) : Input Ω (Y H) where
  heat := H
  embed := base H (1/4)
  inj := base_inj
  D := 1
  positive := one_pos
  step t ht w := by rw [one_mul]; exact diff_le w ht

end Finn.SpatialEmbedding
