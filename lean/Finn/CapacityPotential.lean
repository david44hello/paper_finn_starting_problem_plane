-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CapacityStream

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.Capacity

open Finn.Geometry

/-! A normalized stream function given by a radial integral. Symmetry of
the derivative of the rotated one-form is precisely zero divergence. -/

def rotate : Vec →L[ℝ] Plane →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem rotate_apply (v : Vec) (z : Plane) : rotate v z = v 0 * z.2 - v 1 * z.1 := rfl

def potential (f : Field) (y : Plane) : ℝ := ∫ r in (0 : ℝ)..1, rotate (f (r • y)) y

variable {f g : Field} {y : Plane} {M : ℝ}

private theorem symmetric (L : Plane →L[ℝ] Vec) (hd : L (axis 0) 0 + L (axis 1) 1 = 0)
    (v w : Plane) : rotate (L v) w = rotate (L w) v := by
  have h (z : Plane) : L z = z.1 • L (axis 0) + z.2 • L (axis 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [axis]
  rw [rotate_apply, rotate_apply, h v, h w]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (v.1 * w.2 - v.2 * w.1) * hd

theorem potential_deriv (hf : ContDiff ℝ ∞ f) (hd : ∀ y, divV f y = 0) (y : Plane) :
    HasFDerivAt (potential f) (rotate (f y)) y := by
  let form := rotate ∘ f
  let d := fun z => rotate.comp (fderiv ℝ f z)
  have hω : ∀ z ∈ (univ : Set Plane), HasFDerivWithinAt form (d z) univ z := fun z _ =>
    (rotate.hasFDerivAt.comp z (hf.differentiable (by simp) z).hasFDerivAt).hasFDerivWithinAt
  have hc := (convex_univ (𝕜 := ℝ) (E := Plane)).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    hω (fun z _ v _ w _ => symmetric (fderiv ℝ f z)
      (by simpa only [divV, Fin.sum_univ_two, Dx] using hd z) v w) (mem_univ 0) (mem_univ y)
  simp only [curveIntegral_segment, AffineMap.lineMap_apply_module,
    smul_zero, zero_add, sub_zero, hasFDerivWithinAt_univ, form, Function.comp_apply] at hc
  exact hc

theorem potential_smooth (hf : ContDiff ℝ ∞ f) (hd : ∀ y, divV f y = 0) :
    ContDiff ℝ ∞ (potential f) := by
  have h := potential_deriv hf hd
  refine contDiff_infty_iff_fderiv.mpr ⟨fun y => (h y).differentiableAt, ?_⟩
  rw [show fderiv ℝ (potential f) = rotate ∘ f from funext fun y => (h y).fderiv]
  exact rotate.contDiff.comp hf

theorem potential_velocity (hf : ContDiff ℝ ∞ f) (hd : ∀ y, divV f y = 0) :
    streamVelocity (potential f) = f := by
  funext y
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, (potential_deriv hf hd y).fderiv,
    rotate_apply, axis]

@[simp] theorem potential_zero (f : Field) : potential f 0 = 0 := by
  simp [potential]

theorem norm_le_radius (y : Plane) : ‖y‖ ≤ radius y := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

private theorem rotate_le (v : Vec) (hv : ‖v‖ ≤ M) (y : Plane) :
    ‖rotate v y‖ ≤ ‖rotate‖ * M * radius y := by
  have h := (rotate.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  exact ((rotate v).le_opNorm y).trans
    (mul_le_mul h (norm_le_radius y) (norm_nonneg _) ((norm_nonneg _).trans h))

private theorem scaled_le {r : ℝ} (hr : r ∈ Set.uIoc (0 : ℝ) 1) (hy : radius y ≤ 1) :
    ‖r • y‖ ≤ 1 := by
  rw [uIoc_of_le zero_le_one] at hr
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans ((norm_le_radius y).trans hy)

theorem potential_le (hm : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ M) (hy : radius y ≤ 1) :
    ‖potential f y‖ ≤ ‖rotate‖ * M * radius y := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => rotate_le _ (hm _ (scaled_le hr hy)) y)).trans_eq ?_
  simp

theorem potential_sub_le (hf : Continuous f) (hg : Continuous g)
    (hm : ∀ z, ‖z‖ ≤ 1 → ‖f z - g z‖ ≤ M) (hy : radius y ≤ 1) :
    ‖potential f y - potential g y‖ ≤ ‖rotate‖ * M * radius y := by
  have hi (v : Field) (hv : Continuous v) :
      IntervalIntegrable (fun r : ℝ => rotate (v (r • y)) y) volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (rotate.continuous.comp (hv.comp (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  rw [potential, potential, ← intervalIntegral.integral_sub (hi f hf) (hi g hg)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖rotate‖ * M * radius y) ?_).trans_eq ?_
  · intro r hr
    simpa only [map_sub] using!
      rotate_le _ (hm _ (scaled_le hr hy)) y
  · simp

end Finn.Capacity
