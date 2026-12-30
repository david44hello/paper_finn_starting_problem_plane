-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DirichletCut
public import Finn.DirichletParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Dirichlet

open Finn.Geometry Vorticity

/-! Exact commutator and cancellation of the drift. -/

variable {η ψ χ : Scalar} {u : Field} {R B : ℝ} {x : Plane}

def mainTerm (η ψ : Scalar) : Scalar := η^2 * Δs ψ

def remainder (η ψ : Scalar) : Scalar := fun y =>
  ∑ i, (2 * first η i y * Dx i ψ y + second η i i y * ψ y)

def envelope (ψ : Scalar) (R : ℝ) : Scalar := fun y => ‖streamVelocity ψ y‖ + ‖ψ y‖ / R

def transport (χ ψ : Scalar) : Scalar := fun y =>
  (1/2 : ℝ) * (Dx 0 χ y * ‖streamVelocity ψ y‖^2) +
    inner ℝ (streamVelocity ψ y) (Dx 0 (ψ • streamVelocity χ) y)

theorem Cut.power (h : Cut η R B) {n : ℕ} (hn : 0 < n) :
    SmoothTest univ (η ^ n) := by
  refine ⟨h.smooth.pow _, ?_, subset_univ _⟩
  cases n with
  | zero => omega
  | succ n => rw [pow_succ]; exact h.compact.mul_left

theorem Cut.product (h : Cut η R B) (hψ : ContDiff ℝ ∞ ψ) :
    SmoothTest univ (η^4 * ψ) :=
  ⟨(h.power (by decide : 0 < 4)).1.mul hψ, (h.power (by decide : 0 < 4)).2.1.mul_right,
    subset_univ _⟩

theorem Cut.main (h : Cut η R B) (hψ : ContDiff ℝ ∞ ψ) :
    SmoothTest univ (mainTerm η ψ) :=
  ⟨(h.power (by decide : 0 < 2)).1.mul (smooth_lap hψ),
    (h.power (by decide : 0 < 2)).2.1.mul_right, subset_univ _⟩

theorem remainder_out (hy : x ∉ tsupport η) : remainder η ψ x = 0 := by
  simp [remainder, first_out hy, second_out hy]

theorem Cut.err (h : Cut η R B) (hψ : ContDiff ℝ ∞ ψ) :
    SmoothTest univ (remainder η ψ) := by
  have hc : HasCompactSupport (remainder η ψ) :=
    HasCompactSupport.intro h.compact (fun _ hy => remainder_out hy)
  refine ⟨?_, hc, subset_univ _⟩
  unfold remainder
  exact ContDiff.sum (fun i _ =>
    ((contDiff_const.mul (first_smooth h.smooth i)).mul (smooth_Dx hψ i)).add
      ((second_smooth h.smooth i i).mul hψ))

theorem lap_expand (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ) :
    Δs (η^4 * ψ) = η^2 * (mainTerm η ψ + remainder η ψ) := by
  have hχ : ContDiff ℝ ∞ (η^4) := hη.pow _
  have he (i : Fin 2) :
      Dx i (Dx i (η^4 * ψ)) =
        η^4 * Dx i (Dx i ψ) + Dx i ψ * Dx i (η^4) +
        (ψ * Dx i (Dx i (η^4)) + Dx i (η^4) * Dx i ψ) := by
    rw [Dx_mul hχ hψ, Dx_add (g := η^4 * Dx i ψ) (k := ψ * Dx i (η^4))
      (hχ.mul (smooth_Dx hψ _)) (hψ.mul (smooth_Dx hχ _)),
      Dx_mul hχ (smooth_Dx hψ _), Dx_mul hψ (smooth_Dx hχ _)]
  funext y
  simp only [Δs, he, Dx_Dx_four hη]
  simp only [Dx_four hη, mainTerm, Δs, remainder, Fin.sum_univ_two,
    Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  ring

theorem Cut.remainder_bound (h : Cut η R B) (hr : 0 < R) (hb : 0 ≤ B)
    (ψ : Scalar) (x : Plane) :
    ‖remainder η ψ x‖ ≤ (4*B / R) * envelope ψ R x := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 2, (2 * (B / R) * ‖streamVelocity ψ x‖ + B / R^2 * ‖ψ x‖) := by
      refine Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      gcongr
      · exact h.slope _ _
      · exact partial_le _ _ _
      · exact h.curvature _ _ _
    _ ≤ _ := by
      rw [Fin.sum_univ_two, envelope]
      field_simp
      linarith [mul_nonneg hb (norm_nonneg (ψ x))]

theorem stream_mul (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) :
    streamVelocity (χ * ψ) = χ • streamVelocity ψ + ψ • streamVelocity χ := by
  funext y
  ext i
  fin_cases i <;> simp [streamVelocity, Dx_mul hχ hψ]
  ring

theorem Dx_smul (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u) (i : Fin 2) (y : Plane) :
    Dx i (χ • u) y = χ y • Dx i u y + Dx i χ y • u y := by
  have h := ((hχ.differentiable (by simp) y).hasFDerivAt.smul
    (hu.differentiable (by simp) y).hasFDerivAt).fderiv
  simp [Dx, h, add_comm]

theorem test_smul_left (hχ : SmoothTest univ χ) (hu : ContDiff ℝ ∞ u) :
    SmoothTest univ (χ • u) :=
  ⟨hχ.1.smul hu, hχ.2.1.smul_right, subset_univ _⟩

theorem test_smul_right (hχ : ContDiff ℝ ∞ χ) (hu : SmoothTest univ u) :
    SmoothTest univ (χ • u) :=
  ⟨hχ.smul hu.1, hu.2.1.smul_left, subset_univ _⟩

theorem transport_int (hχ : SmoothTest univ χ) (hψ : ContDiff ℝ ∞ ψ) :
    Integrable (transport χ ψ) := by
  have hu := smooth_streamVelocity hψ
  have hi : Integrable (fun y => Dx 0 χ y * ‖streamVelocity ψ y‖^2) :=
    ((smooth_Dx hχ.1 0).continuous.mul (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (test_Dx hχ 0).2.1.mul_right
  exact (hi.const_mul (1/2)).fun_add
    (int_dot hu.continuous (test_Dx (test_smul_right hψ (smoothTest_streamVelocity hχ)) 0))

private theorem half_flux (hχ : SmoothTest univ χ) (hu : ContDiff ℝ ∞ u) :
    (∫ y, inner ℝ (Dx 0 u y) ((χ • u) y)) =
      -((1/2 : ℝ) * ∫ y, Dx 0 χ y * ‖u y‖^2) := by
  have h := parts_dot hu (test_smul_left hχ hu) 0
  have hi : Integrable (fun y => Dx 0 χ y * ‖u y‖^2) :=
    ((smooth_Dx hχ.1 0).continuous.mul (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (test_Dx hχ 0).2.1.mul_right
  have he (y : Plane) : inner ℝ (u y) (Dx 0 (χ • u) y) =
      inner ℝ (Dx 0 u y) ((χ • u) y) + Dx 0 χ y * ‖u y‖^2 := by
    rw [Dx_smul hχ.1 hu, inner_add_right, show (χ • u) y = χ y • u y from rfl,
      real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
  simp_rw [he] at h
  rw [integral_add (int_dot (smooth_Dx hu 0).continuous (test_smul_left hχ hu)) hi] at h
  linarith

/-- No derivative of the unknown velocity remains on the right. -/
theorem drift_cancel (hχ : SmoothTest univ χ) (hψ : ContDiff ℝ ∞ ψ) :
    (∫ y, inner ℝ (Dx 0 (streamVelocity ψ) y) (streamVelocity (χ * ψ) y)) =
      -(∫ y, transport χ ψ y) := by
  have hu := smooth_streamVelocity hψ
  have hv := test_smul_right hψ (smoothTest_streamVelocity hχ)
  have hc := (smooth_Dx hu 0).continuous
  have hi : Integrable (fun y => Dx 0 χ y * ‖streamVelocity ψ y‖^2) :=
    ((smooth_Dx hχ.1 0).continuous.mul (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (test_Dx hχ 0).2.1.mul_right
  simp only [stream_mul hχ.1 hψ, Pi.add_apply, inner_add_right, transport]
  rw [integral_add (int_dot hc (test_smul_left hχ hu)) (int_dot hc hv),
    integral_add (hi.const_mul (1/2)) (int_dot hu.continuous (test_Dx hv 0)), integral_const_mul,
    half_flux hχ hu, parts_dot hu hv]
  ring

theorem transport_out (h : Cut η R B) (hψ : ContDiff ℝ ∞ ψ) (hy : x ∉ tsupport η) :
    transport (η^4) ψ x = 0 := by
  have hd : ContDiff ℝ ∞ (η^4) := h.smooth.pow _
  rw [transport, Dx_smul hψ (smooth_streamVelocity hd), Dx_rot hd]
  simp only [streamVelocity, Dx_Dx_four h.smooth]
  have hz : (!₂[0, 0] : Vec) = 0 := by ext i; fin_cases i <;> rfl
  simp [Dx_four h.smooth, image_eq_zero_of_notMem_tsupport hy, hz]

theorem Cut.power_le (h : Cut η R B) (x : Plane) :
    ‖η x ^ 2‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (h.values x).1 (h.values x).2

private theorem rotated_norm (a b : ℝ) : ‖(!₂[a, -b] : Vec)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]⟩

theorem Cut.first_bound (h : Cut η R B) (i : Fin 2) (x : Plane) :
    ‖Dx i (η^4) x‖ ≤ B / R := by
  rw [Dx_four h.smooth, Pi.mul_apply, Pi.pow_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.power_le x)).trans (h.slope i x)

theorem Cut.second_bound (h : Cut η R B) (i j : Fin 2) (x : Plane) :
    ‖Dx i (Dx j (η^4)) x‖ ≤ B / R^2 := by
  rw [Dx_Dx_four h.smooth, Pi.mul_apply, Pi.pow_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.power_le x)).trans (h.curvature i j x)

theorem Cut.transport_bound (h : Cut η R B) (hψ : ContDiff ℝ ∞ ψ) (hr : 0 < R)
    (hb : 0 ≤ B) (x : Plane) :
    ‖transport (η^4) ψ x‖ ≤ 3 * B / R * envelope ψ R x ^ 2 := by
  have hd : ContDiff ℝ ∞ (η^4) := h.smooth.pow _
  have ha : ‖streamVelocity (η^4) x‖ ≤ B/R + B/R :=
    (rotated_norm _ _).trans (add_le_add (h.first_bound 1 x) (h.first_bound 0 x))
  have hb' : ‖Dx 0 (streamVelocity (η^4)) x‖ ≤ B/R^2 + B/R^2 := by
    rw [Dx_rot hd]
    exact (rotated_norm _ _).trans
      (add_le_add (h.second_bound 0 1 x) (h.second_bound 0 0 x))
  rw [transport, Dx_smul hψ (smooth_streamVelocity hd)]
  refine (norm_add_le _ _).trans (le_trans
    (add_le_add le_rfl (norm_inner_le_norm _ _)) ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    Real.norm_of_nonneg (sq_nonneg _)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))).trans ?_
  rw [norm_smul, norm_smul]
  have hq := add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.first_bound 0 x)
      (sq_nonneg ‖streamVelocity ψ x‖)) (by norm_num : (0:ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hb' (norm_nonneg (ψ x)))
        (mul_le_mul (partial_le ψ 0 x) ha (norm_nonneg _) (norm_nonneg _))) (norm_nonneg (streamVelocity ψ x)))
  refine hq.trans ?_
  unfold envelope
  field_simp
  linarith only [show 0 ≤ B*R^2*‖streamVelocity ψ x‖^2 by positivity,
    show 0 ≤ B*R*‖streamVelocity ψ x‖*‖ψ x‖ by positivity, show 0 ≤ B*‖ψ x‖^2 by positivity]

end Finn.Dirichlet
