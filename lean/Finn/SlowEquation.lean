-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields
public import Finn.SpatialScale

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SlowEquation

open scoped ContDiff

def velocity (a : ℝ) (U : Field) : Field := fun x => a • (e₁ + U (a • x))

private theorem Dx_affine (c : ℝ) (hc : c ≠ 0) (b : Vec) (f : Field)
    (i : Fin 2) (x : Plane) :
    Dx i (fun y => c • (b + f y)) x = c • Dx i f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h := congrArg (fun L : Plane →L[ℝ] Vec => L (axis i))
      ((hf.hasFDerivAt.const_add b).const_smul c).fderiv
    exact h
  · have hn : ¬ DifferentiableAt ℝ (fun y => c • (b + f y)) x := by
      intro hd
      apply hf
      have hback : DifferentiableAt ℝ
          (fun y => c⁻¹ • (c • (b + f y)) - b) x :=
        (hd.const_smul c⁻¹).sub_const b
      simpa only [inv_smul_smul₀ hc, add_sub_cancel_left] using hback
    unfold Dx
    rw [fderiv_zero_of_not_differentiableAt hn,
      fderiv_zero_of_not_differentiableAt hf]
    simp

private theorem Dx_velocity {a : ℝ} (ha : 0 < a) (U : Field) (i : Fin 2) :
    Dx i (velocity a U) = fun y => a ^ 2 • Dx i U (a • y) := by
  funext y
  unfold velocity
  rw [Dx_affine a ha.ne' e₁ (fun z : Plane => U (a • z)) i y,
    SpatialScale.derivative_dilate U ha i y, smul_smul, pow_two]

private theorem lap_velocity {a : ℝ} (ha : 0 < a) (U : Field) (x : Plane) :
    lap (velocity a U) x = a ^ 3 • lap U (a • x) := by
  unfold lap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := Dx_affine (a ^ 2) (pow_ne_zero 2 ha.ne') 0
    (fun z : Plane => Dx i U (a • z)) i x
  simp only [zero_add] at h
  rw [Dx_velocity ha U i, h,
    SpatialScale.derivative_dilate (Dx i U) ha i x,
    smul_smul, pow_succ a 2]

private theorem Dx_tensor (u : Field) (x : Plane)
    (hu : DifferentiableAt ℝ u x) (j : Fin 2) :
    Dx j (fun z => tensor u u z j) x =
      (u x j) • Dx j u x + (Dx j u x j) • u x := by
  let q : Vec →ₗ[ℝ] ℝ :=
    { toFun := fun v => v j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p : Vec →L[ℝ] ℝ := q.toContinuousLinearMap
  have hp : HasFDerivAt (fun z => u z j)
      (p.comp (fderiv ℝ u x)) x :=
    p.hasFDerivAt.comp x hu.hasFDerivAt
  have ht := congrArg (fun L : Plane →L[ℝ] Vec => L (axis j))
    (hp.smul hu.hasFDerivAt).fderiv
  exact ht

private theorem tensor_sum (u : Field) (x : Plane)
    (hu : DifferentiableAt ℝ u x) (hd : divV u x = 0) (i : Fin 2) :
    (∑ j, Dx j (fun z => tensor u u z j) x i) =
      u x 0 * Dx 0 u x i + u x 1 * Dx 1 u x i := by
  unfold divV at hd
  rw [Fin.sum_univ_two] at hd
  rw [Fin.sum_univ_two, Dx_tensor u x hu 0, Dx_tensor u x hu 1]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination u x i * hd

theorem rescaled_equation {a : ℝ} (ha : 0 < a) {U : Field} {π : Plane → ℝ} (x : Plane)
    (hU : ContDiffAt ℝ ∞ U (a • x))
    (hπ : ContDiffAt ℝ ∞ π (a • x)) (hdiv : divV U (a • x) = 0)
    (heq : ∀ i, Dx 0 U (a • x) i - lap U (a • x) i +
      (∑ j, Dx j (fun z => tensor U U z j) (a • x) i) + Dx i π (a • x) = 0) :
    divV (velocity a U) x = 0 ∧ ∀ i, -lap (velocity a U) x i +
      (∑ j, Dx j (fun z => tensor (velocity a U) (velocity a U) z j) x i) +
      Dx i (fun z : Plane => a^2 * π (a • z)) x = 0 := by
  have hu : DifferentiableAt ℝ U (a • x) :=
    hU.differentiableAt (by simp)
  have hp : DifferentiableAt ℝ π (a • x) :=
    hπ.differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun z : Plane => a • z) x := by
    fun_prop
  have hv : DifferentiableAt ℝ (velocity a U) x := by
    unfold velocity
    exact ((hu.comp x hs).const_add e₁).const_smul a
  have hvdiv : divV (velocity a U) x = 0 := by
    unfold divV
    rw [Fin.sum_univ_two, Dx_velocity ha U 0, Dx_velocity ha U 1]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hd := hdiv
    unfold divV at hd
    rw [Fin.sum_univ_two] at hd
    linear_combination a ^ 2 * hd
  have hpressure (i : Fin 2) :
      Dx i (fun z : Plane => a ^ 2 * π (a • z)) x =
        a ^ 3 * Dx i π (a • x) := by
    have hpa : DifferentiableAt ℝ (fun z : Plane => π (a • z)) x :=
      hp.comp x hs
    have hmul : Dx i (fun z : Plane => a ^ 2 * π (a • z)) x =
        (a ^ 2) • Dx i (fun z : Plane => π (a • z)) x := by
      have h := congrArg (fun L : Plane →L[ℝ] ℝ => L (axis i))
        (hpa.hasFDerivAt.const_smul (a ^ 2)).fderiv
      exact h
    rw [hmul, SpatialScale.derivative_dilate π ha i x,
      smul_smul, smul_eq_mul, pow_succ a 2]
  refine ⟨hvdiv, fun i => ?_⟩
  have he := heq i
  rw [tensor_sum U (a • x) hu hdiv i] at he
  rw [tensor_sum (velocity a U) x hv hvdiv i, lap_velocity ha U x,
    Dx_velocity ha U 0, Dx_velocity ha U 1, hpressure i]
  have he₀ : e₁ 0 = 1 := rfl
  have he₁ : e₁ 1 = 0 := rfl
  simp only [velocity, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, he₀, he₁]
  linear_combination a ^ 3 * he

end Finn.SlowEquation
