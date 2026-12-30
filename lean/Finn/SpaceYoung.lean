-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Finn.Minkowski

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Finn.SpaceYoung

/-- The joint L² norm in time and the transverse coordinate. -/
def two (g : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ t : ℝ, ∫⁻ y : ℝ, (g t y) ^ 2) ^ (1 / 2 : ℝ)

/-- Apply integral Minkowski to the pair of time and transverse variables. -/
theorem two_integral_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (F : α → ℝ × ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    two (fun t y => ∫⁻ x, F x (t, y) ∂μ) ≤
      ∫⁻ x, two (fun t y => F x (t, y)) ∂μ := by
  have h := Finn.Minkowski.integral_le μ
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) F hF
  rw [lintegral_prod _ ((hF.lintegral_prod_left (μ := μ)).pow_const (2 : ℕ)).aemeasurable] at h
  refine h.trans (le_of_eq (lintegral_congr fun x => ?_))
  rw [lintegral_prod _ ((hF.of_uncurry_left (x := x)).pow_const (2 : ℕ)).aemeasurable]
  rfl

/-- A transverse L² bound uniform in time lifts to the joint norm, since
translation by the fixed delay preserves Lebesgue measure. -/
theorem two_shift_le (g f : ℝ → ℝ → ℝ≥0∞) (C : ℝ≥0∞) (τ : ℝ)
    (hf : Measurable (Function.uncurry f))
    (h : ∀ t, (∫⁻ y : ℝ, g t y ^ 2) ^ (1 / 2 : ℝ) ≤
      C * (∫⁻ y : ℝ, f (t - τ) y ^ 2) ^ (1 / 2 : ℝ)) :
    two g ≤ C * two f := by
  have sq_iff (a b : ℝ≥0∞) :
      a ^ (1 / 2 : ℝ) ≤ C * b ^ (1 / 2 : ℝ) ↔ a ≤ C ^ 2 * b := by
    rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_inv_rpow (by norm_num),
      ENNReal.rpow_two]
  let B (t : ℝ) := ∫⁻ y : ℝ, f t y ^ 2
  have hB : Measurable B := (hf.pow_const (2 : ℕ)).lintegral_prod_right' (ν := volume)
  unfold two
  rw [sq_iff]
  calc
    _ ≤ ∫⁻ t : ℝ, C ^ 2 * B (t - τ) := lintegral_mono fun t => (sq_iff _ _).mp (h t)
    _ = ∫⁻ t : ℝ, C ^ 2 * B t := lintegral_sub_right_eq_self (fun t => C ^ 2 * B t) τ
    _ = _ := lintegral_const_mul _ hB

private theorem measurable_slice (k f : ℝ → ℝ → ℝ≥0∞)
    (hk : Measurable (Function.uncurry k)) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ × ℝ =>
      ∫⁻ z : ℝ, k q.1 (q.2.2 - z) * f (q.2.1 - q.1) z) := by
  apply Measurable.lintegral_prod_right
  exact (hk.comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.sub measurable_snd))).mul
    (hf.comp ((measurable_fst.snd.fst.sub measurable_fst.fst).prodMk measurable_snd))

/-- Lift the weighted transverse Young inequality to the causal time convolution
in the proof of the Hardy estimate. -/
theorem time_young
    (weighted : ∀ (w k f : ℝ → ℝ≥0∞), Measurable w → Measurable k → Measurable f →
      (∫⁻ y : ℝ, (w y * ∫⁻ z : ℝ, k (y - z) * f z) ^ 2) ^ (1 / 2 : ℝ) ≤
        (∫⁻ y : ℝ, w y ^ 4) ^ (1 / 4 : ℝ) *
        (∫⁻ y : ℝ, k y ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) *
        (∫⁻ y : ℝ, f y ^ 2) ^ (1 / 2 : ℝ))
    (w : ℝ → ℝ≥0∞) (k f : ℝ → ℝ → ℝ≥0∞)
    (hw : Measurable w) (hk : Measurable (Function.uncurry k))
    (hf : Measurable (Function.uncurry f)) :
    two (fun t y => w y * ∫⁻ τ in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, k τ (y - z) * f (t - τ) z) ≤
      (∫⁻ y : ℝ, w y ^ 4) ^ (1 / 4 : ℝ) *
      (∫⁻ τ in Set.Ioi (0 : ℝ), (∫⁻ y : ℝ, k τ y ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)) *
      two f := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let W := (∫⁻ y : ℝ, w y ^ 4) ^ (1 / 4 : ℝ)
  let K (τ : ℝ) := (∫⁻ y : ℝ, k τ y ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)
  let G (τ : ℝ) (p : ℝ × ℝ) := ∫⁻ z : ℝ, k τ (p.2 - z) * f (p.1 - τ) z
  have hG : Measurable (Function.uncurry G) := measurable_slice k f hk hf
  have hK : Measurable K :=
    ((hk.pow_const (4 / 3 : ℝ)).lintegral_prod_right' (ν := volume)).pow_const _
  calc
    _ = two (fun t y => ∫⁻ τ, w y * G τ (t, y) ∂μ) := by
      congr 1
      funext t y
      exact (lintegral_const_mul _ (hG.of_uncurry_right (y := (t, y)))).symm
    _ ≤ ∫⁻ τ, two (fun t y => w y * G τ (t, y)) ∂μ :=
      two_integral_le μ (fun τ p => w p.2 * G τ p) ((hw.comp measurable_snd.snd).mul hG)
    _ ≤ ∫⁻ τ, W * K τ * two f ∂μ := by
      refine lintegral_mono fun τ => ?_
      refine two_shift_le (fun t y => w y * G τ (t, y)) f (W * K τ) τ hf fun t => ?_
      exact weighted w (k τ) (f (t - τ)) hw hk.of_uncurry_left hf.of_uncurry_left
    _ = _ := by
      have hWK : Measurable (fun τ => W * K τ) := measurable_const.mul hK
      rw [lintegral_mul_const _ hWK, lintegral_const_mul W hK]

end Finn.SpaceYoung
