-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

open scoped Pointwise in
theorem rescale_hardy (a b : ℝ)
    (hfin : (∫⁻ z : ℝ, ENNReal.ofReal (|1-z| ^ a * |z| ^ b)) ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≠ 0 →
      (∫⁻ z : ℝ, ENNReal.ofReal (|x-z| ^ a * |z| ^ b)) =
        ENNReal.ofReal (C * |x| ^ (a+b+1)) := by
  let F : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (|1-t| ^ a * |t| ^ b)
  change (∫⁻ t : ℝ, F t) ≠ ⊤ at hfin
  refine ⟨(∫⁻ t : ℝ, F t).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro x hx
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hnonneg : 0 ≤ |x| ^ a * |x| ^ b := by positivity
  have hpow : |x| ^ (a+b+1) = |x| ^ a * |x| ^ b * |x| := by
    rw [Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_one]
  have hscale :
      (∫⁻ z : ℝ, F (x⁻¹ * z)) =
        ENNReal.ofReal |x| * (∫⁻ t : ℝ, F t) := by
    have hm : Measurable (fun z : ℝ => x⁻¹ * z) := by fun_prop
    have hF : Measurable F := by
      unfold F
      fun_prop
    have hmap : Measure.map (fun z : ℝ => x⁻¹ * z) volume =
        ENNReal.ofReal |x| • (volume : Measure ℝ) := by
      ext s hs
      rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul]
      have hpre : (fun z : ℝ => x⁻¹ * z) ⁻¹' s = x • s := by
        ext y
        change x⁻¹ * y ∈ s ↔ ∃ z ∈ s, x * z = y
        constructor
        · intro h
          refine ⟨x⁻¹ * y, h, ?_⟩
          rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
        · rintro ⟨z, hz, rfl⟩
          rwa [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
      rw [hpre, Measure.addHaar_smul]
      simp
    rw [← lintegral_map hF hm, hmap, lintegral_smul_measure, smul_eq_mul]
  calc
    (∫⁻ z : ℝ, ENNReal.ofReal (|x-z| ^ a * |z| ^ b)) =
        ∫⁻ z : ℝ, ENNReal.ofReal (|x| ^ a * |x| ^ b) * F (x⁻¹ * z) := by
      refine lintegral_congr fun z => ?_
      have hsub : x - z = x * (1 - x⁻¹ * z) := by
        rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      have hz : |z| ^ b = |x| ^ b * |x⁻¹ * z| ^ b := by
        rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
          ← abs_mul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      dsimp only [F]
      rw [← ENNReal.ofReal_mul hnonneg]
      apply congrArg ENNReal.ofReal
      rw [hsub, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hz]
      ac_rfl
    _ = ENNReal.ofReal ((∫⁻ t : ℝ, F t).toReal * |x| ^ (a+b+1)) := by
      rw [lintegral_const_mul']
      · rw [hscale, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hfin, hpow, ENNReal.ofReal_mul hnonneg]
        ac_rfl
      · exact ENNReal.ofReal_ne_top

end Finn
