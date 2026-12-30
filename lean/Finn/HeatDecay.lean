-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AdjointFree

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.HeatDecay

private theorem one_formula (f : Field) (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 1 volume = ∫⁻ y, ‖f y‖ₑ := by
  simp [eLpNorm, eLpNorm', hf]

private theorem four_thirds_formula (f : Field)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (4/3) volume =
      (∫⁻ y, ‖f y‖ₑ ^ (4/3 : ℝ)) ^ (3/4 : ℝ) := by
  have hr : (4/3 : ℝ≥0∞).toReal = 4/3 := by
    norm_num [ENNReal.toReal_div]
  have h₀ : (4/3 : ℝ≥0∞) ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hr
    norm_num at hr
  have htop : (4/3 : ℝ≥0∞) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hr
    norm_num at hr
  simp only [eLpNorm, ite_eq_left hf, ite_eq_right h₀, ite_eq_right htop, eLpNorm', hr, one_div,
    show (4/3 : ℝ)⁻¹ = 3/4 by norm_num]

private theorem heatDensity_le_inv {k : ℝ} (hk : 0 < k) (x : Plane) :
    Adjoint.heatDensity k x ≤ k⁻¹ := by
  have he : Real.exp (-(radius x ^ 2) / (4*k)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hden : k ≤ 4 * Real.pi * k := by
    have hp : 1 ≤ 4 * Real.pi := by
      linarith [Real.pi_gt_three]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hk.le
  unfold Adjoint.heatDensity
  calc
    _ ≤ 1 / (4 * Real.pi * k) :=
      div_le_div_of_nonneg_right he (by positivity)
    _ ≤ 1 / k := one_div_le_one_div_of_le hk hden
    _ = k⁻¹ := one_div _

private theorem vec_ofReal_norm (v : Vec) :
    ENNReal.ofReal ‖v‖ = ‖v‖ₑ := by
  change ENNReal.ofReal (‖v‖₊ : ℝ) = (‖v‖₊ : ℝ≥0∞)
  rw [ENNReal.ofReal_coe_nnreal]

private theorem heat_smul_le {k : ℝ} (hk : 0 < k) (x : Plane) (v : Vec) :
    ‖Adjoint.heatDensity k x • v‖ₑ ≤ ENNReal.ofReal k⁻¹ * ‖v‖ₑ := by
  rw [← vec_ofReal_norm, ← vec_ofReal_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Adjoint.heatDensity_nonneg hk x),
    ENNReal.ofReal_mul (Adjoint.heatDensity_nonneg hk x)]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (heatDensity_le_inv hk x)) bot_le

private theorem freeAdjoint_pointwise (g : Field) (hg : Continuous g)
    (h : Speed) (t : ℝ) {k : ℝ} (hk : 0 < k) (y : Plane) :
    ‖freeAdjoint h t k g y‖ₑ ≤ ENNReal.ofReal k⁻¹ * eLpNorm g 1 volume := by
  let x : Plane := y + ((∫ s in t-k..t, h s), 0)
  rw [freeAdjoint, ite_eq_right hk.ne']
  change ‖∫ z : Plane, Adjoint.heatDensity k (x - z) • g z‖ₑ ≤ _
  calc
    _ ≤ ∫⁻ z : Plane, ‖Adjoint.heatDensity k (x - z) • g z‖ₑ := by
      apply eNorm_integral_le_lintegral_eNorm
    _ ≤ ∫⁻ z : Plane, ENNReal.ofReal k⁻¹ * ‖g z‖ₑ := by
      apply lintegral_mono
      intro z
      exact heat_smul_le hk (x - z) (g z)
    _ = ENNReal.ofReal k⁻¹ * eLpNorm g 1 volume := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        one_formula g hg.aestronglyMeasurable]

private theorem split_power (x : ℝ≥0∞) :
    x ^ (4/3 : ℝ) = x ^ (1/3 : ℝ) * x := by
  rw [show (4/3 : ℝ) = 1/3 + 1 by norm_num,
    ENNReal.rpow_add_of_nonneg, ENNReal.rpow_one] <;> norm_num

private theorem combine_powers (b M : ℝ≥0∞) :
    ((b * M) ^ (1/3 : ℝ) * M) ^ (3/4 : ℝ) = M * b ^ (1/4 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg, ← ENNReal.rpow_mul,
    show (1/3 : ℝ) * (3/4) = 1/4 by norm_num,
    ENNReal.mul_rpow_of_nonneg, mul_assoc,
    ← ENNReal.rpow_add_of_nonneg,
    show (1/4 : ℝ) + 3/4 = 1 by norm_num,
    ENNReal.rpow_one, mul_comm] <;> norm_num

private theorem interpolate {u : Field} {b M : ℝ≥0∞}
    (hb : b ≠ ⊤) (hM : M ≠ ⊤)
    (hu : eLpNorm u 1 volume ≤ M)
    (hpoint : ∀ y, ‖u y‖ₑ ≤ b * M) :
    eLpNorm u (4/3) volume ≤ M * b ^ (1/4 : ℝ) := by
  have hum : AEStronglyMeasurable u volume := by
    by_contra h
    have ht : eLpNorm u 1 volume = ⊤ := by
      simp [eLpNorm, h]
    rw [ht] at hu
    exact hM (top_unique hu)
  have hc : (b * M) ^ (1/3 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hb hM)
  have hi : (∫⁻ y, ‖u y‖ₑ ^ (4/3 : ℝ)) ≤ (b * M) ^ (1/3 : ℝ) * M := by
    calc
      _ ≤ ∫⁻ y, (b * M) ^ (1/3 : ℝ) * ‖u y‖ₑ := by
        apply lintegral_mono
        intro y
        change ‖u y‖ₑ ^ (4/3 : ℝ) ≤ (b * M) ^ (1/3 : ℝ) * ‖u y‖ₑ
        rw [split_power]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.rpow_le_rpow (hpoint y) (by norm_num)) bot_le
      _ = (b * M) ^ (1/3 : ℝ) * eLpNorm u 1 volume := by
        rw [lintegral_const_mul' _ _ hc, one_formula u hum]
      _ ≤ (b * M) ^ (1/3 : ℝ) * M :=
        mul_le_mul_of_nonneg_left hu bot_le
  rw [four_thirds_formula u hum]
  calc
    _ ≤ ((b * M) ^ (1/3 : ℝ) * M) ^ (3/4 : ℝ) :=
      ENNReal.rpow_le_rpow hi (by norm_num)
    _ = M * b ^ (1/4 : ℝ) := combine_powers b M

private theorem scale_power {k : ℝ} (hk : 0 < k) :
    (ENNReal.ofReal k⁻¹) ^ (1/4 : ℝ) = ENNReal.ofReal (k ^ (-1/4 : ℝ)) := by
  rw [show (-1/4 : ℝ) = (-1 : ℝ) * (1/4) by norm_num,
    Real.rpow_mul hk.le, Real.rpow_neg_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ k⁻¹)
      (by norm_num : (0 : ℝ) ≤ 1/4)]

theorem decay_free {g : Field} (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Speed, ∀ t k : ℝ, 1 ≤ k →
      eLpNorm (freeAdjoint h t k g) (4/3) volume ≤ ENNReal.ofReal (C * k ^ (-1/4:ℝ)) := by
  have hgi : Integrable g volume := hg.integrable_of_hasCompactSupport hs
  have hfin : eLpNorm g 1 volume ≠ ⊤ := by
    rw [one_formula g hg.aestronglyMeasurable]
    exact ne_of_lt hgi.hasFiniteIntegral
  refine ⟨(eLpNorm g 1 volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro h t k hk
  have hk₀ : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
    ← scale_power hk₀]
  exact interpolate ENNReal.ofReal_ne_top hfin
    (Adjoint.freeAdjoint_le hg h t hk₀.le le_rfl (by simp))
    (freeAdjoint_pointwise g hg h t hk₀)

end Finn.HeatDecay
