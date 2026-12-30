-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DirichletGrowth
public import Finn.WindowDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Dirichlet

open Finn.Geometry Vorticity

/-! Integration by parts on the plane. All signed integrals used to
test the equation are integrable by compact support of the right factor. -/

variable {u v : Field} {f g ψ p : Scalar}

theorem test_Dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Plane → E}
    (hw : SmoothTest univ w) (i : Fin 2) : SmoothTest univ (Dx i w) :=
  ⟨smooth_Dx hw.1 i, hw.2.1.fderiv_apply ℝ (axis i), subset_univ _⟩

theorem int_dot (hu : Continuous u) (hv : SmoothTest univ v) :
    Integrable (fun x => inner ℝ (u x) (v x)) :=
  (hu.inner hv.1.continuous).integrable_of_hasCompactSupport
    (hv.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => subset_tsupport v (show v x ≠ 0 from fun h => hx (by simp [h])))
      (isClosed_tsupport _)))

theorem parts_dot (hu : ContDiff ℝ ∞ u) (hv : SmoothTest univ v) (i : Fin 2) :
    (∫ x, inner ℝ (Dx i u x) (v x)) = -(∫ x, inner ℝ (u x) (Dx i v x)) := by
  symm
  apply neg_eq_iff_eq_neg.mpr
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := u) (g := v) (v := axis i)
    (int_dot (smooth_Dx hu i).continuous hv) (int_dot hu.continuous (test_Dx hv i))
    (int_dot hu.continuous hv) (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => hv.1.differentiable (by simp) x)

theorem int_mul (hf : Continuous f) (hg : SmoothTest univ g) :
    Integrable (fun x => f x * g x) :=
  (hf.mul hg.1.continuous).integrable_of_hasCompactSupport hg.2.1.mul_left

theorem parts_mul (hf : ContDiff ℝ ∞ f) (hg : SmoothTest univ g) (i : Fin 2) :
    (∫ x, Dx i f x * g x) = -(∫ x, f x * Dx i g x) := by
  symm
  apply neg_eq_iff_eq_neg.mpr
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := g) (v := axis i)
    (int_mul (smooth_Dx hf i).continuous hg) (int_mul hf.continuous (test_Dx hg i))
    (int_mul hf.continuous hg) (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.1.differentiable (by simp) x)

def column (u : Field) (j : Fin 2) : Field := fun x => tensor u u x j

def pressureGrad (p : Scalar) : Field := fun x => !₂[Dx 0 p x, Dx 1 p x]

def convection (u : Field) : Field := fun x => ∑ i, Dx i (column u i) x

def residual (u : Field) (p : Scalar) : Field :=
  fun x => Dx 0 u x - lap u x + convection u x + pressureGrad p x

theorem smooth_column (hu : ContDiff ℝ ∞ u) (i : Fin 2) :
    ContDiff ℝ ∞ (column u i) := (contDiff_euclidean.mp hu i).smul hu

theorem continuous_pressure (hp : ContDiff ℝ ∞ p) : Continuous (pressureGrad p) := by
  apply ContDiff.continuous (𝕜 := ℝ) (n := ∞)
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact smooth_Dx hp 0
  · exact smooth_Dx hp 1

theorem continuous_convection (hu : ContDiff ℝ ∞ u) : Continuous (convection u) :=
  continuous_finsetSum _ fun i _ => (smooth_Dx (smooth_column hu i) i).continuous

theorem continuous_lap (hu : ContDiff ℝ ∞ u) : Continuous (lap u) :=
  continuous_finsetSum _ fun i _ => (smooth_Dx (smooth_Dx hu i) i).continuous

theorem continuous_residual (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) :
    Continuous (residual u p) :=
  (((smooth_Dx hu 0).continuous.sub (continuous_lap hu)).add
    (continuous_convection hu)).add (continuous_pressure hp)

theorem pressure_zero (hp : ContDiff ℝ ∞ p) (hv : SmoothTest univ v)
    (hd : ∀ x, divV v x = 0) :
    (∫ x, inner ℝ (pressureGrad p x) (v x)) = 0 := by
  have ht (i : Fin 2) : SmoothTest univ (fun x => v x i) :=
    ⟨contDiff_euclidean.mp hv.1 i, hv.2.1.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => subset_tsupport v
        (show v x ≠ 0 from fun h => hx (by simp [h]))) (isClosed_tsupport _)), subset_univ _⟩
  have h (x : Plane) : inner ℝ (pressureGrad p x) (v x) = ∑ i, Dx i p x * v x i := by
    simp [pressureGrad, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, mul_comm]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => int_mul (smooth_Dx hp i).continuous (ht i))]
  simp_rw [parts_mul hp (ht _) _]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _
    (fun i _ => int_mul hp.continuous (test_Dx (ht i) i))]
  unfold divV at hd
  simp only [← Dx_proj hv.1, ← Finset.mul_sum, hd, mul_zero, integral_zero, neg_zero]

theorem int_pair {F : Force} (hF : ∀ j, Continuous (fun x => F x j))
    (hv : SmoothTest univ v) : Integrable (fun x => pair (F x) (grad v x)) :=
  integrable_finsetSum _ fun i _ => int_dot (hF i) (test_Dx hv i)

theorem parts_div {F : Force} (hF : ∀ j, ContDiff ℝ ∞ (fun x => F x j))
    (hv : SmoothTest univ v) :
    (∫ x, inner ℝ (∑ i, Dx i (fun y => F y i) x) (v x)) =
      -(∫ x, pair (F x) (grad v x)) := by
  simp only [sum_inner, pair, grad]
  rw [integral_finsetSum _ (fun i _ => int_dot (smooth_Dx (hF i) i).continuous hv),
    integral_finsetSum _ (fun i _ => int_dot (hF i).continuous (test_Dx hv i))]
  simp_rw [parts_dot (hF _) hv _, Finset.sum_neg_distrib]

theorem test_lap (hg : SmoothTest univ g) : SmoothTest univ (Δs g) :=
  ⟨smooth_lap hg.1, (test_Dx (test_Dx hg 0) 0).2.1.add (test_Dx (test_Dx hg 1) 1).2.1,
    subset_univ _⟩

/-- Moving one derivative from the Laplacian of the velocity onto the
rotated test converts the pairing into the product of two Laplacians. -/
theorem parts_lap (hψ : ContDiff ℝ ∞ ψ) (hg : SmoothTest univ g) :
    (∫ x, inner ℝ (lap (streamVelocity ψ) x) (streamVelocity g x)) =
      -(∫ x, Δs ψ x * Δs g x) := by
  have he (x : Plane) : inner ℝ (lap (streamVelocity ψ) x) (streamVelocity g x) =
      Dx 0 (Δs ψ) x * Dx 0 g x + Dx 1 (Δs ψ) x * Dx 1 g x := by
    simp [lap_rot hψ, streamVelocity, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, Dx_lap hψ]
    ring
  have hi := (smooth_lap hψ).continuous
  have hΔ (x : Plane) : Δs g x = Dx 0 (Dx 0 g) x + Dx 1 (Dx 1 g) x := rfl
  simp_rw [he, hΔ, mul_add]
  rw [integral_add (int_mul (smooth_Dx (smooth_lap hψ) 0).continuous (test_Dx hg 0))
    (int_mul (smooth_Dx (smooth_lap hψ) 1).continuous (test_Dx hg 1)),
    parts_mul (smooth_lap hψ) (test_Dx hg 0), parts_mul (smooth_lap hψ) (test_Dx hg 1),
    integral_add (int_mul hi (test_Dx (test_Dx hg 0) 0))
      (int_mul hi (test_Dx (test_Dx hg 1) 1))]
  ring

theorem gradient_pair (hψ : ContDiff ℝ ∞ ψ) (hg : SmoothTest univ g) :
    (∫ x, pair (grad (streamVelocity ψ) x) (grad (streamVelocity g) x)) =
      ∫ x, Δs ψ x * Δs g x := by
  have he := parts_div (F := grad (streamVelocity ψ))
    (fun i => smooth_Dx (smooth_streamVelocity hψ) i) (smoothTest_streamVelocity hg)
  exact neg_injective (he.symm.trans (parts_lap hψ hg))

theorem gradient_square (hg : SmoothTest univ g) :
    (∫ x, matrixSize (grad (streamVelocity g) x)^2) = ∫ x, Δs g x ^ 2 := by
  have he (A : Tensor) : matrixSize A ^ 2 = pair A A := by
    simp only [matrixSize, Real.sq_sqrt (show 0 ≤ ∑ i, ‖A i‖ ^ 2 by positivity),
      pair, real_inner_self_eq_norm_sq]
  simp_rw [he, sq (Δs g _)]
  exact gradient_pair hg.1 hg

theorem test_equation (hψ : ContDiff ℝ ∞ ψ) (hp : ContDiff ℝ ∞ p)
    (hg : SmoothTest univ g) :
    (∫ x, inner ℝ (residual (streamVelocity ψ) p x) (streamVelocity g x)) =
    (∫ x, inner ℝ (Dx 0 (streamVelocity ψ) x) (streamVelocity g x)) +
    (∫ x, Δs ψ x * Δs g x) -
    ∫ x, pair (tensor (streamVelocity ψ) (streamVelocity ψ) x) (grad (streamVelocity g) x) := by
  have hu := smooth_streamVelocity hψ
  have hv := smoothTest_streamVelocity hg
  have ha := int_dot (smooth_Dx hu 0).continuous hv
  have hb := int_dot (continuous_lap hu) hv
  have hc := int_dot (continuous_convection hu) hv
  have hd := int_dot (continuous_pressure hp) hv
  simp only [residual, inner_add_left, inner_sub_left]
  rw [integral_add ((ha.sub' hb).fun_add hc) hd, integral_add (ha.sub' hb) hc, integral_sub ha hb,
    pressure_zero hp hv (divV_streamVelocity hg.1), parts_lap hψ hg]
  have he : (∫ x, inner ℝ (convection (streamVelocity ψ) x) (streamVelocity g x)) =
      -(∫ x, pair (tensor (streamVelocity ψ) (streamVelocity ψ) x)
        (grad (streamVelocity g) x)) :=
    parts_div (F := tensor (streamVelocity ψ) (streamVelocity ψ)) (smooth_column hu) hv
  rw [he]
  ring

end Finn.Dirichlet
