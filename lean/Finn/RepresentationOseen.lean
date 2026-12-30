-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationMoments
public import Finn.HardyBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
namespace Oseen
open Vorticity

/-! Explicit unshifted kernels for the positive-order terms. Write
R x = (-x₂,x₁). The Gaussian-regularized inverse curl has profile
R x times moment 0 divided by 2π. The two arrays below are its first
and second derivative formulas, including the values at the origin.
The stress contraction uses exactly the Hessian coefficients of
Vorticity.forceTerm. -/

def coord (i : Fin 2) (x : Plane) := if i = 0 then x.1 else x.2
def turn (x : Plane) : Vec := !₂[-x.2, x.1]

def first (i : Fin 2) (τ : ℝ) (x : Plane) : Vec :=
  (2 * Real.pi)⁻¹ • (moment 0 τ (radius x) • turn (axis i) -
    (2 * moment 1 τ (radius x) * coord i x) • turn x)

def second (i j : Fin 2) (τ : ℝ) (x : Plane) : Vec :=
  (2 * Real.pi)⁻¹ • ((4 * moment 2 τ (radius x) * coord i x * coord j x) • turn x -
    (2 * moment 1 τ (radius x)) • (coord j x • turn (axis i) +
      coord i x • turn (axis j) + coord i (axis j) • turn x))

def divergence (τ : ℝ) (x : Plane) : Tensor →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F => ∑ i, ∑ j, A F i j • second i j τ x
    map_add' := by
      intro F G
      have h (i j) : A (F+G) i j = A F i j + A G i j := by
        simp [A, U]
        split_ifs <;> ring
      simp only [h, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro c F
      have h (i j) : A (c • F) i j = c * A F i j := by
        simp [A, U]
      simp only [h, mul_smul, RingHom.id_apply, Finset.smul_sum] }

def J : Kernels := ⟨first, second, divergence⟩

theorem norm_turn (x : Plane) : ‖turn x‖ = radius x := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ radius x from Real.sqrt_nonneg _),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, radius, Real.sq_sqrt (by positivity)]
  simp [turn, add_comm]

theorem radius_axis (i : Fin 2) : radius (axis i) = 1 := by
  unfold axis
  split <;> norm_num [radius]

theorem coord_le (i : Fin 2) (x : Plane) : |coord i x| ≤ radius x := by
  unfold coord
  split
  · exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem norm_scale (u : Vec) : ‖(2 * Real.pi)⁻¹ • u‖ ≤ ‖u‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (by linarith [Real.pi_gt_three]))

variable {τ : ℝ}

theorem first_le (ht : 0 < τ) (i : Fin 2) (x : Plane) :
    ‖first i τ x‖ ≤ 72 * ((radius x + Real.sqrt τ)^2)⁻¹ := by
  let b := radius x + Real.sqrt τ
  have hr : 0 ≤ radius x := Real.sqrt_nonneg _
  have hb : 0 < b := by unfold b; positivity
  have hx : radius x ≤ b := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine (norm_scale _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, norm_smul, norm_turn, radius_axis, norm_turn, mul_one,
    Real.norm_of_nonneg (moment_nonneg _ _ _), norm_mul,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (moment_nonneg _ _ _)), Real.norm_eq_abs]
  calc
    _ ≤ 2 * (4/b^2)^(0+1:ℕ) + (2 * (2 * (4/b^2)^(1+1:ℕ)) * b) * b := by
      have h0 := moment_le ht hr (by decide : 0 ≤ 2)
      have h1 := moment_le ht hr (by decide : 1 ≤ 2)
      have hi := (coord_le i x).trans hx
      gcongr
    _ = 72 * (b^2)⁻¹ := by
      norm_num only [Nat.reduceAdd]
      field_simp
      ring

private theorem linear_le (i j : Fin 2) (x : Plane) :
    ‖coord j x • turn (axis i) + coord i x • turn (axis j) +
      coord i (axis j) • turn x‖ ≤ 3 * radius x := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, norm_turn, radius_axis, mul_one]
  have h := coord_le i (axis j)
  rw [radius_axis] at h
  linarith [coord_le i x, coord_le j x, mul_le_mul_of_nonneg_right h
    (show 0 ≤ radius x from Real.sqrt_nonneg _)]

theorem second_le (ht : 0 < τ) (i j : Fin 2) (x : Plane) :
    ‖second i j τ x‖ ≤ 704 * ((radius x + Real.sqrt τ)^3)⁻¹ := by
  let b := radius x + Real.sqrt τ
  have hr : 0 ≤ radius x := Real.sqrt_nonneg _
  have hb : 0 < b := by unfold b; positivity
  have hx : radius x ≤ b := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine (norm_scale _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, norm_smul, norm_turn, norm_mul, norm_mul,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (moment_nonneg _ _ _)),
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (moment_nonneg _ _ _)),
    Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ 4 * (2 * (4/b^2)^(2+1:ℕ)) * b * b * b +
        2 * (2 * (4/b^2)^(1+1:ℕ)) * (3*b) := by
      have h1 := moment_le ht hr (by decide : 1 ≤ 2)
      have h2 := moment_le ht hr (le_refl 2)
      have hi := (coord_le i x).trans hx
      have hj := (coord_le j x).trans hx
      have hl := (linear_le i j x).trans (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 3))
      gcongr
    _ = 704 * (b^3)⁻¹ := by
      norm_num only [Nat.reduceAdd]
      field_simp
      ring

private theorem contraction_le (ht : 0 < τ) (x : Plane) (F : Tensor) {m : ℝ}
    (hm : 0 ≤ m) (hA : ∀ i j, |A F i j| ≤ m) :
    ‖divergence τ x F‖ ≤ 2816 * ((radius x + Real.sqrt τ)^3)⁻¹ * m := by
  have h (i j : Fin 2) : ‖A F i j • second i j τ x‖ ≤
      m * (704 * ((radius x + Real.sqrt τ)^3)⁻¹) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hA i j) (second_le ht i j x) (norm_nonneg _) hm
  change ‖∑ i, ∑ j, A F i j • second i j τ x‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)).trans_eq ?_)
  simp
  ring

theorem divergence_le (ht : 0 < τ) (x : Plane) (F : Tensor) :
    ‖divergence τ x F‖ ≤ 2816 * ((radius x + Real.sqrt τ)^3)⁻¹ * matrixSize F :=
  contraction_le ht x F (Real.sqrt_nonneg _) (A_bound F)

theorem divergence_opNorm_le (ht : 0 < τ) (x : Plane) :
    ‖divergence τ x‖ ≤ 2816 * ((radius x + Real.sqrt τ)^3)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold radius; positivity)
  intro F
  apply contraction_le ht x F (norm_nonneg F)
  intro i j
  rw [A, abs_neg]
  exact (U_bound (F j) i).trans (norm_le_pi_norm F j)

/-- One common normalization for the whole finite-time formula. -/
theorem bounds : J.Bounds 2816 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i τ ht w
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat (n := 2816), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    exact (first_le ht i w).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (by unfold radius; positivity))
  · intro i j τ ht w
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat (n := 2816), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    exact (second_le ht i j w).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (by unfold radius; positivity))
  intro τ ht w F
  rw [← ofReal_norm, ← ENNReal.ofReal_ofNat (n := 2816), ← ENNReal.ofReal_mul (by norm_num),
    Real.eNorm_of_nonneg (show 0 ≤ matrixSize F from Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul' (show 0 ≤ matrixSize F from Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (divergence_le ht w F)

/-! Joint measurability, including the values outside the positive time
axis. The moving endpoint is represented by a measurable indicator. -/

theorem measurable_moment (k : ℕ) :
    Measurable (fun p : ℝ × Plane => moment k p.1 (radius p.2)) := by
  let S := {q : (ℝ × Plane) × ℝ | 0 < q.2 ∧ q.2 ≤ 1 / (4 * q.1.1)}
  let f := fun q : (ℝ × Plane) × ℝ => q.2^k * Real.exp (-(radius q.1.2 ^ 2 * q.2))
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (by fun_prop))
  have hf : Measurable f := by unfold f radius; fun_prop
  have he (p : ℝ × Plane) :
      moment k p.1 (radius p.2) = ∫ s : ℝ, S.indicator f (p,s) := by
    rw [moment, ← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (ae_of_all _ fun _ => rfl)
  simp_rw [he]
  exact (hf.indicator hS).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_turn : Measurable turn := by
  suffices h : ContDiff ℝ 1 turn from h.continuous.measurable
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> simp [turn] <;> fun_prop

private theorem measurable_coord (i : Fin 2) : Measurable (coord i) := by
  unfold coord
  split <;> fun_prop

theorem measurable_first (i : Fin 2) : Measurable (Function.uncurry (first i)) := by
  have hi : Measurable (fun p : ℝ × Plane => coord i p.2) :=
    (measurable_coord i).comp measurable_snd
  have r (c : ℝ) : Measurable fun _ : ℝ × Plane => c := measurable_const
  have v : Measurable fun _ : ℝ × Plane => turn (axis i) := measurable_const
  exact (r (2 * Real.pi)⁻¹).smul (((measurable_moment 0).smul v).sub
    ((((r 2).mul (measurable_moment 1)).mul hi).smul
      (measurable_turn.comp measurable_snd)))

theorem measurable_second (i j : Fin 2) : Measurable (Function.uncurry (second i j)) := by
  have hc (l : Fin 2) : Measurable (fun p : ℝ × Plane => coord l p.2) :=
    (measurable_coord l).comp measurable_snd
  have ht : Measurable (fun p : ℝ × Plane => turn p.2) := measurable_turn.comp measurable_snd
  have r (c : ℝ) : Measurable fun _ : ℝ × Plane => c := measurable_const
  have v (l : Fin 2) : Measurable fun _ : ℝ × Plane => turn (axis l) := measurable_const
  exact (r (2 * Real.pi)⁻¹).smul
    ((((((r 4).mul (measurable_moment 2)).mul (hc i)).mul (hc j)).smul ht).sub
      (((r 2).mul (measurable_moment 1)).smul
        ((((hc j).smul (v i)).add ((hc i).smul (v j))).add
          ((r (coord i (axis j))).smul ht))))

private def coefficient (i j : Fin 2) : Tensor →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun F => A F i j
    map_add' := by
      intro F G
      simp [A, U]
      split_ifs <;> ring
    map_smul' := by intro a F; simp [A, U] }

theorem measurable_divergence : Measurable (Function.uncurry divergence) := by
  let L := fun i j => StrongDual.smulRightL ℝ Tensor Vec (coefficient i j)
  have he : Function.uncurry divergence = fun p : ℝ × Plane =>
      ∑ i, ∑ j, L i j (second i j p.1 p.2) := by
    funext p
    apply ContinuousLinearMap.ext
    intro F
    change (∑ i, ∑ j, A F i j • second i j p.1 p.2) = _
    simp only [Fin.sum_univ_two]
    rfl
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (L i j).continuous.measurable.comp (measurable_second i j)

/-- Lemma 8 uses the continuous linear map norm for the maximum column
norm on tensors. The same constant as for the Frobenius estimate works. -/
theorem projected : ProjectedKernelBound divergence 2816 :=
  ⟨measurable_divergence, fun _ => divergence_opNorm_le⟩

end Oseen
end Finn.Representation
