-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Dilation

private theorem dilation_embedding {a : ℝ} (ha : 0 < a) :
    MeasurableEmbedding (fun y : Plane => a • y) := by
  let e : Plane ≃ᵐ Plane :=
    { toFun := fun y => a • y
      invFun := fun y => a⁻¹ • y
      left_inv := by
        intro y
        simp [smul_smul, ha.ne']
      right_inv := by
        intro y
        simp [smul_smul, ha.ne']
      measurable_toFun := by
        change Measurable (fun y : Plane => a • y)
        fun_prop
      measurable_invFun := by
        change Measurable (fun y : Plane => a⁻¹ • y)
        fun_prop }
  exact e.measurableEmbedding

theorem dilation_measure (K : Set Plane) {a : ℝ} (ha : 0 < a) :
    Measure.map (fun y : Plane => a • y) (dx Kᶜ) =
      ENNReal.ofReal ((a^2)⁻¹) • dx (exterior K a) := by
  have he := dilation_embedding ha
  have hpre : (fun y : Plane => a • y) ⁻¹' (exterior K a) = Kᶜ := by
    rw [exterior, Set.preimage_compl, Set.preimage_image_eq _ he.injective]
  have hdim : Module.finrank ℝ Plane = 2 := by
    norm_num [Plane, Module.finrank_prod]
  unfold dx
  rw [← hpre, ← he.restrict_map, Measure.map_addHaar_smul,
    Measure.restrict_smul]
  all_goals
    first
    | exact ha.ne'
    | simp [hdim, abs_inv, abs_pow, abs_of_pos ha]

private theorem dilation_factor {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) :
    ENNReal.ofReal ((a ^ 2)⁻¹) ^ (p⁻¹).toReal =
      ENNReal.ofReal (a ^ (-2 * (p⁻¹).toReal)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg
    (show 0 ≤ (a ^ 2)⁻¹ by positivity)
    (show 0 ≤ (p⁻¹).toReal from ENNReal.toReal_nonneg)]
  rw [Real.rpow_mul ha.le, Real.rpow_neg ha.le, Real.rpow_two]

theorem dilation_norm {V : Type*} [NormedAddCommGroup V] (K : Set Plane)
    {a : ℝ} (ha : 0 < a) (f : Plane → V) (p : ℝ≥0∞) :
    eLpNorm (fun y : Plane => f (a • y)) p (dx Kᶜ) =
      ENNReal.ofReal (a ^ (-2 * (p⁻¹).toReal)) * eLpNorm f p (dx (exterior K a)) := by
  have he := dilation_embedding ha
  have hc : ENNReal.ofReal ((a ^ 2)⁻¹) ≠ 0 := by positivity
  change eLpNorm (f ∘ (fun y : Plane => a • y)) p (dx Kᶜ) = _
  rw [← he.eLpNorm_map_measure, dilation_measure K ha,
    eLpNorm_smul_measure_of_ne_zero, ← dilation_factor ha p]
  all_goals
    first
    | exact hc
    | simp [one_div, ENNReal.toReal_inv]

end Finn.Dilation
