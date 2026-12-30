-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationDerivatives
import Finn.DirichletParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Finn.PlaneKernel
open Representation.Oseen Vorticity Adjoint
open Dirichlet (int_mul test_Dx parts_mul int_dot parts_dot)

/-! Spatial tests for the representation in Lemma 5. The center can include
any drift displacement. Only the test needs compact support. -/

variable {τ : ℝ} {g : Scalar} {u : Field}

/-- Integrate in the bounded moment parameter after removing the square
root. This also gives smoothness at the center. -/
theorem smooth_regularized (τ : ℝ) : ContDiff ℝ ∞ (regularized τ) := by
  have hm : ContDiff ℝ ∞ (fun x : Plane => moment 0 τ (radius x)) := by
    unfold moment
    apply ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self (by finiteness)
    have hs (x : Plane) : radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    simp only [hs]
    fun_prop
  have ht : ContDiff ℝ ∞ turn := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i <;> simp [turn] <;> fun_prop
  exact (hm.smul ht).const_smul _

theorem smooth_first (τ : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (first i τ) := by
  rw [← dx_regularized]
  exact smooth_Dx (smooth_regularized τ) i

theorem smooth_second (τ : ℝ) (i j : Fin 2) : ContDiff ℝ ∞ (second i j τ) := by
  rw [← dx_first]
  exact smooth_Dx (smooth_first τ i) j

theorem smooth_divergence (τ : ℝ) (F : Tensor) :
    ContDiff ℝ ∞ (fun x => divergence τ x F) := by
  change ContDiff ℝ ∞ (fun x => ∑ i, ∑ j, A F i j • second i j τ x)
  exact ContDiff.sum (fun i _ => ContDiff.sum fun j _ =>
    (smooth_second τ i j).const_smul _)

private theorem smooth_shift (hu : ContDiff ℝ ∞ u) (z : Plane) :
    ContDiff ℝ ∞ (fun y => u (y-z)) :=
  hu.comp (contDiff_id.sub contDiff_const)

private theorem Dx_shift (u : Field) (z : Plane) (i : Fin 2) :
    Dx i (fun y => u (y-z)) = fun y => Dx i u (y-z) := by
  funext y
  rw [Dx, fderiv_comp_sub]
  rfl

private theorem int_heat (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) :
    Integrable (fun y => heatDensity τ (y-z) * g y) :=
  int_mul ((continuous_heatDensity τ).comp (continuous_id.sub continuous_const)) hg

theorem integrable_curl (hu : Continuous u) (hg : SmoothTest univ g) :
    Integrable (fun y => curlTerm (u y) g y) := by
  simp_rw [curlTerm_eq]
  exact int_dot hu (Geometry.smoothTest_streamVelocity hg)

private theorem parts_component (hu : ContDiff ℝ ∞ u) (hg : SmoothTest univ g)
    (i k : Fin 2) :
    (∫ y, Dx i u y k * g y) = -(∫ y, u y k * Dx i g y) := by
  simp_rw [Dx_proj hu]
  exact parts_mul (contDiff_euclidean.mp hu k) hg i

private theorem parts_curl (hu : ContDiff ℝ ∞ u) (hg : SmoothTest univ g) :
    (∫ y, curlTerm (u y) g y) = ∫ y, (Dx 0 u y 1 - Dx 1 u y 0) * g y := by
  have he (y : Plane) : curlTerm (u y) g y = u y 0 * Dx 1 g y - u y 1 * Dx 0 g y := by
    simp [curlTerm, Fin.sum_univ_two, U, sub_eq_add_neg, add_comm]
  have hc := contDiff_euclidean.mp hu
  have hd (i : Fin 2) := contDiff_euclidean.mp (smooth_Dx hu i)
  simp_rw [he, sub_mul]
  rw [integral_sub (int_mul (hc 0).continuous (test_Dx hg 1))
      (int_mul (hc 1).continuous (test_Dx hg 0)),
    integral_sub (int_mul (hd 0 1).continuous hg) (int_mul (hd 1 0).continuous hg),
    parts_component hu hg, parts_component hu hg, neg_sub_neg]

private theorem curl_Dx (hu : ContDiff ℝ ∞ u) (hg : SmoothTest univ g) (i : Fin 2) :
    (∫ y, curlTerm (Dx i u y) g y) = -(∫ y, curlTerm (u y) (Dx i g) y) := by
  have he : Dx i (Geometry.streamVelocity g) = Geometry.streamVelocity (Dx i g) := by
    rw [Dx_rot hg.1, Dx_comm hg.1 i 1, Dx_comm hg.1 i 0]
    rfl
  simp_rw [curlTerm_eq]
  rw [parts_dot hu (Geometry.smoothTest_streamVelocity hg), he]

theorem curl_regularized_test (ht : 0 < τ) (z : Plane) (hg : SmoothTest univ g) :
    Integrable (fun y => curlTerm (regularized τ (y-z)) g y) ∧
    Integrable (fun y => heatDensity τ (y-z) * g y) ∧
    (∫ y, curlTerm (regularized τ (y-z)) g y) = ∫ y, heatDensity τ (y-z) * g y := by
  have hu := smooth_shift (smooth_regularized τ) z
  refine ⟨integrable_curl hu.continuous hg, int_heat τ z hg, ?_⟩
  rw [parts_curl hu hg, Dx_shift, Dx_shift]
  simp_rw [curl_regularized ht]

theorem curl_first (ht : 0 < τ) (z : Plane) (hg : SmoothTest univ g) (i : Fin 2) :
    Integrable (fun y => curlTerm (first i τ (y-z)) g y) ∧
    Integrable (fun y => -heatDensity τ (y-z) * Dx i g y) ∧
    (∫ y, curlTerm (first i τ (y-z)) g y) = ∫ y, -heatDensity τ (y-z) * Dx i g y := by
  have hh := curl_regularized_test ht z (test_Dx hg i)
  have he := curl_Dx (smooth_shift (smooth_regularized τ) z) hg i
  rw [Dx_shift, dx_regularized, hh.2.2] at he
  simp_rw [neg_mul]
  exact ⟨integrable_curl (smooth_shift (smooth_first τ i) z).continuous hg,
    hh.2.1.neg, by rw [integral_neg, he]⟩

theorem curl_second (ht : 0 < τ) (z : Plane) (hg : SmoothTest univ g) (i j : Fin 2) :
    Integrable (fun y => curlTerm (second i j τ (y-z)) g y) ∧
    Integrable (fun y => heatDensity τ (y-z) * Dx j (Dx i g) y) ∧
    (∫ y, curlTerm (second i j τ (y-z)) g y) =
      ∫ y, heatDensity τ (y-z) * Dx j (Dx i g) y := by
  have he := curl_Dx (smooth_shift (smooth_first τ i) z) hg j
  rw [Dx_shift, dx_first, (curl_first ht z (test_Dx hg j) i).2.2, Dx_comm hg.1 i j] at he
  simp only [neg_mul, integral_neg, neg_neg] at he
  exact ⟨integrable_curl (smooth_shift (smooth_second τ i j) z).continuous hg,
    int_heat τ z (test_Dx (test_Dx hg i) j), he⟩

/-! Contraction with the two columns of a constant stress. -/

private theorem contract (F : Tensor) (f : Fin 2 → Fin 2 → Scalar)
    (hi : ∀ i j, Integrable (f i j)) :
    Integrable (fun y => ∑ i, ∑ j, A F i j * f i j y) ∧
    (∫ y, ∑ i, ∑ j, A F i j * f i j y) = ∑ i, ∑ j, A F i j * ∫ y, f i j y := by
  have h (i : Fin 2) : Integrable (fun y => ∑ j, A F i j * f i j y) :=
    integrable_finsetSum _ fun j _ => (hi i j).const_mul _
  refine ⟨integrable_finsetSum _ fun i _ => h i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => h i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul (A F i j))]
  simp_rw [integral_const_mul]

private theorem divergence_inner (τ : ℝ) (x : Plane) (F : Tensor) (v : Vec) :
    inner ℝ (divergence τ x F) v =
      ∑ i, ∑ j, A F i j * inner ℝ (second i j τ x) v := by
  change inner ℝ (∑ i, ∑ j, A F i j • second i j τ x) v = _
  simp only [sum_inner, real_inner_smul_left]

/-- With the column convention of `Tensor` the two derivatives on the
test give exactly the coefficients of `forceTerm`. -/
theorem curl_divergence (ht : 0 < τ) (z : Plane) (hg : SmoothTest univ g) (F : Tensor) :
    Integrable (fun y => curlTerm (divergence τ (y-z) F) g y) ∧
    Integrable (fun y => heatDensity τ (y-z) * forceTerm F g y) ∧
    (∫ y, curlTerm (divergence τ (y-z) F) g y) =
      ∫ y, heatDensity τ (y-z) * forceTerm F g y := by
  have h := curl_second ht z hg
  have hl := contract F (fun i j y => curlTerm (second i j τ (y-z)) g y)
    (fun i j => (h i j).1)
  have hr := contract F (fun i j y => heatDensity τ (y-z) * Dx j (Dx i g) y)
    (fun i j => (h i j).2.1)
  have he (y : Plane) : curlTerm (divergence τ (y-z) F) g y =
      ∑ i, ∑ j, A F i j * curlTerm (second i j τ (y-z)) g y := by
    simp only [curlTerm_eq, divergence_inner]
  simp_rw [he, forceTerm, Finset.mul_sum, mul_left_comm (heatDensity τ _) (A F _ _)]
  refine ⟨hl.1, hr.1, ?_⟩
  rw [hl.2, hr.2]
  simp_rw [fun i j => (h i j).2.2]

/-! The Gaussian contribution of an earlier velocity. -/

theorem curl_gaussian (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) (v : Vec) :
    Integrable (fun y => curlTerm (heatDensity τ (y-z) • v) g y) ∧
    Integrable (fun y => heatDensity τ (y-z) * curlTerm v g y) ∧
    (∫ y, curlTerm (heatDensity τ (y-z) • v) g y) =
      ∫ y, heatDensity τ (y-z) * curlTerm v g y := by
  have hc : Continuous (fun y => heatDensity τ (y-z) • v) :=
    ((continuous_heatDensity τ).comp (continuous_id.sub continuous_const)).smul continuous_const
  have hi := integrable_curl hc hg
  simp only [curlTerm_eq, real_inner_smul_left] at hi ⊢
  exact ⟨hi, hi, trivial⟩

/-! Scalar gradient tests. We retain the integrability statement when
passing a derivative from the field to the test. -/

private theorem int_grad_component (hu : Continuous u) (hg : SmoothTest univ g) (i : Fin 2) :
    Integrable (fun y => u y i * Dx i g y) :=
  int_mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu) (test_Dx hg i)

theorem integrable_grad (hu : Continuous u) (hg : SmoothTest univ g) :
    Integrable (fun y => ∑ i, u y i * Dx i g y) :=
  integrable_finsetSum _ fun i _ => int_grad_component hu hg i

private theorem grad_zero (hu : ContDiff ℝ ∞ u) (hg : SmoothTest univ g)
    (hd : ∀ y, divV u y = 0) :
    ZeroIntegral (fun y => ∑ i, u y i * Dx i g y) := by
  have hi (i : Fin 2) : Integrable (fun y => Dx i u y i * g y) :=
    int_mul (contDiff_euclidean.mp (smooth_Dx hu i) i).continuous hg
  have he (i : Fin 2) : (∫ y, u y i * Dx i g y) = -(∫ y, Dx i u y i * g y) :=
    neg_eq_iff_eq_neg.mp (parts_component hu hg i i).symm
  refine ⟨integrable_grad hu.continuous hg, ?_⟩
  rw [integral_finsetSum _ (fun i _ => int_grad_component hu.continuous hg i)]
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hi i)]
  unfold divV at hd
  simp only [← Finset.sum_mul, hd, zero_mul, integral_zero, neg_zero]

private theorem grad_Dx (hu : ContDiff ℝ ∞ u) (hg : SmoothTest univ g) (i : Fin 2)
    (h : ZeroIntegral (fun y => ∑ k, u y k * Dx k (Dx i g) y)) :
    ZeroIntegral (fun y => ∑ k, Dx i u y k * Dx k g y) := by
  have hd := (smooth_Dx hu i).continuous
  have he (k : Fin 2) : (∫ y, Dx i u y k * Dx k g y) =
      -(∫ y, u y k * Dx k (Dx i g) y) := by
    rw [parts_component hu (test_Dx hg k), Dx_comm hg.1 i k]
  refine ⟨integrable_grad hd hg, ?_⟩
  rw [integral_finsetSum _ (fun k _ => int_grad_component hd hg k)]
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _
    (fun k _ => int_grad_component hu.continuous (test_Dx hg i) k), h.2, neg_zero]

theorem grad_regularized (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) :
    ZeroIntegral (fun y => ∑ k, regularized τ (y-z) k * Dx k g y) := by
  apply grad_zero (smooth_shift (smooth_regularized τ) z) hg
  intro y
  simp only [divV, Dx_shift]
  exact div_regularized τ (y-z)

theorem grad_first (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) (i : Fin 2) :
    ZeroIntegral (fun y => ∑ k, first i τ (y-z) k * Dx k g y) := by
  have he := grad_Dx (smooth_shift (smooth_regularized τ) z) hg i
    (grad_regularized τ z (test_Dx hg i))
  rw [Dx_shift, dx_regularized] at he
  exact he

theorem grad_second (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) (i j : Fin 2) :
    ZeroIntegral (fun y => ∑ k, second i j τ (y-z) k * Dx k g y) := by
  have he := grad_Dx (smooth_shift (smooth_first τ i) z) hg j
    (grad_first τ z (test_Dx hg j) i)
  rw [Dx_shift, dx_first] at he
  exact he

theorem grad_divergence (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) (F : Tensor) :
    ZeroIntegral (fun y => ∑ k, divergence τ (y-z) F k * Dx k g y) := by
  have h := grad_second τ z hg
  have hc := contract F (fun i j y => ∑ k, second i j τ (y-z) k * Dx k g y)
    (fun i j => (h i j).1)
  have hd (v : Vec) (y : Plane) :
      (∑ k, v k * Dx k g y) = inner ℝ v !₂[Dx 0 g y, Dx 1 g y] := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
  have he (y : Plane) : (∑ k, divergence τ (y-z) F k * Dx k g y) =
      ∑ i, ∑ j, A F i j * ∑ k, second i j τ (y-z) k * Dx k g y := by
    simp only [hd, divergence_inner]
  simp_rw [he]
  refine ⟨hc.1, ?_⟩
  rw [hc.2]
  simp only [fun i j => (h i j).2, mul_zero, Finset.sum_const_zero]

private theorem solenoidal_of_grad
    (h : ∀ g : Scalar, SmoothTest univ g → ZeroIntegral (fun y => ∑ k, u y k * Dx k g y)) :
    Solenoidal univ u := by
  intro g hg
  rw [dx, Measure.restrict_univ]
  exact (h g hg).2

theorem solenoidal_regularized (τ : ℝ) (z : Plane) :
    Solenoidal univ (fun y => regularized τ (y-z)) :=
  solenoidal_of_grad fun _ hg => grad_regularized τ z hg

theorem solenoidal_first (τ : ℝ) (z : Plane) (i : Fin 2) :
    Solenoidal univ (fun y => first i τ (y-z)) :=
  solenoidal_of_grad fun _ hg => grad_first τ z hg i

theorem solenoidal_second (τ : ℝ) (z : Plane) (i j : Fin 2) :
    Solenoidal univ (fun y => second i j τ (y-z)) :=
  solenoidal_of_grad fun _ hg => grad_second τ z hg i j

theorem solenoidal_divergence (τ : ℝ) (z : Plane) (F : Tensor) :
    Solenoidal univ (fun y => divergence τ (y-z) F) :=
  solenoidal_of_grad fun _ hg => grad_divergence τ z hg F

/-- A fixed vector multiplied by the Gaussian retains a gradient term. -/
theorem grad_gaussian (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) (v : Vec) :
    Integrable (fun y => ∑ k, (heatDensity τ (y-z) • v) k * Dx k g y) ∧
    Integrable (fun y => heatDensity τ (y-z) * ∑ k, v k * Dx k g y) ∧
    (∫ y, ∑ k, (heatDensity τ (y-z) • v) k * Dx k g y) =
      ∫ y, heatDensity τ (y-z) * ∑ k, v k * Dx k g y := by
  have hc : Continuous (fun y => heatDensity τ (y-z) • v) :=
    ((continuous_heatDensity τ).comp (continuous_id.sub continuous_const)).smul continuous_const
  have hi := integrable_grad hc hg
  simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hi ⊢
  exact ⟨hi, hi, trivial⟩

private theorem heat_sum (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) (c : Fin 2 → ℝ) :
    (∫ y, heatDensity τ (y-z) * ∑ k, c k * Dx k g y) =
      ∑ k, c k * ∫ y, heatDensity τ (y-z) * Dx k g y := by
  simp_rw [Finset.mul_sum, mul_left_comm (heatDensity τ _) (c _)]
  rw [integral_finsetSum _ (fun k _ => (int_heat τ z (test_Dx hg k)).const_mul (c k))]
  simp_rw [integral_const_mul]

theorem curl_gaussian_sum (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) (v : Vec) :
    (∫ y, curlTerm (heatDensity τ (y-z) • v) g y) =
      ∑ k, U v k * ∫ y, heatDensity τ (y-z) * Dx k g y :=
  (curl_gaussian τ z hg v).2.2.trans (heat_sum τ z hg (U v))

theorem grad_gaussian_sum (τ : ℝ) (z : Plane) (hg : SmoothTest univ g) (v : Vec) :
    (∫ y, ∑ k, (heatDensity τ (y-z) • v) k * Dx k g y) =
      ∑ k, v k * ∫ y, heatDensity τ (y-z) * Dx k g y :=
  (grad_gaussian τ z hg v).2.2.trans (heat_sum τ z hg v)

end Finn.PlaneKernel
