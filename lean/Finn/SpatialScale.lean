-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialScale

open scoped ContDiff

theorem derivative_dilate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Plane → V) {a : ℝ} (ha : 0 < a) (i : Fin 2) (x : Plane) :
    Dx i (fun y : Plane => f (a • y)) x = a • Dx i f (a • x) := by
  let L : Plane →L[ℝ] Plane := a • ContinuousLinearMap.id ℝ Plane
  by_cases hf : DifferentiableAt ℝ f (a • x)
  · have hf' : HasFDerivAt f (fderiv ℝ f (a • x)) (L x) :=
      hf.hasFDerivAt
    have hL : HasFDerivAt L L x := L.hasFDerivAt
    have hc := hf'.comp x hL
    change fderiv ℝ (f ∘ L) x (axis i) =
      a • fderiv ℝ f (a • x) (axis i)
    rw [hc.fderiv, ContinuousLinearMap.comp_apply]
    exact map_smul (fderiv ℝ f (a • x)) a (axis i)
  · have hn : ¬ DifferentiableAt ℝ (fun y : Plane => f (a • y)) x := by
      intro hd
      apply hf
      have hi : DifferentiableAt ℝ (fun y : Plane => a⁻¹ • y) (a • x) := by
        fun_prop
      have hd' : DifferentiableAt ℝ (fun y : Plane => f (a • y))
          (a⁻¹ • (a • x)) := by
        rw [inv_smul_smul₀ ha.ne']
        exact hd
      simpa only [Function.comp_def, smul_inv_smul₀ ha.ne'] using
        hd'.comp (a • x) hi
    unfold Dx
    rw [fderiv_zero_of_not_differentiableAt hn,
      fderiv_zero_of_not_differentiableAt hf]
    simp

open MeasureTheory.Measure in
theorem solenoidal_dilate_compact (K : Set Plane) (hK : IsCompact K) (u : Field)
    {a : ℝ} (ha : 0 < a) (hu : Solenoidal (exterior K a) u) :
    Solenoidal Kᶜ (fun y => u (a • y)) := by
  intro φ hφ
  let ψ : Plane → ℝ := fun y => φ (a⁻¹ • y)
  have hd : Continuous (fun y : Plane => a • y) := by
    fun_prop
  have hψ : SmoothTest univ ψ := by
    refine ⟨?_, ?_, Set.subset_univ _⟩
    · have hi : ContDiff ℝ ∞ (fun y : Plane => a⁻¹ • y) := by
        fun_prop
      exact hφ.1.comp hi
    · have hc : IsCompact (tsupport φ) := hφ.2.1
      have him : IsCompact ((fun y : Plane => a • y) '' tsupport φ) :=
        hc.image hd
      change IsCompact (closure (Function.support ψ))
      apply him.of_isClosed_subset isClosed_closure
      apply closure_minimal _ him.isClosed
      intro y hy
      exact ⟨a⁻¹ • y,
        subset_closure (show a⁻¹ • y ∈ Function.support φ from hy),
        smul_inv_smul₀ ha.ne' y⟩
  have hKc : MeasurableSet Kᶜ :=
    hK.isClosed.measurableSet.compl
  have he : MeasurableSet (exterior K a) :=
    (hK.image hd).isClosed.measurableSet.compl
  let g : Plane → ℝ := fun y => ∑ i, u y i * Dx i ψ y
  have hz : (∫ y, (exterior K a).indicator g y) = 0 := by
    rw [integral_indicator he]
    exact hu ψ hψ
  have hscaled :
      (∫ x : Plane, (exterior K a).indicator g (a • x)) = 0 := by
    rw [integral_comp_smul, hz]
    simp
  let f : Plane → ℝ := fun x => ∑ i, u (a • x) i * Dx i φ x
  have hfg : Kᶜ.indicator f =
      fun x => a * (exterior K a).indicator g (a • x) := by
    funext x
    have hx : a • x ∈ exterior K a ↔ x ∈ Kᶜ := by
      change (a • x ∉ (fun y : Plane => a • y) '' K) ↔ x ∉ K
      apply not_congr
      constructor
      · rintro ⟨y, hy, hyx⟩
        change a • y = a • x at hyx
        have heq : y = x := by
          simpa only [inv_smul_smul₀ ha.ne'] using
            congrArg (fun z : Plane => a⁻¹ • z) hyx
        exact heq ▸ hy
      · intro hxK
        exact ⟨x, hxK, rfl⟩
    by_cases h : x ∈ Kᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hx.mpr h)]
      dsimp only [f, g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hD : Dx i ψ (a • x) = a⁻¹ * Dx i φ x := by
        unfold ψ
        rw [derivative_dilate φ (inv_pos.mpr ha),
          inv_smul_smul₀ ha.ne', smul_eq_mul]
      rw [hD, mul_left_comm a, ← mul_assoc a,
        mul_inv_cancel₀ ha.ne', one_mul]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (mt hx.mp h), mul_zero]
  change (∫ x in Kᶜ, f x) = 0
  rw [← integral_indicator hKc, hfg, integral_const_mul, hscaled, mul_zero]

theorem solenoidal_dilate (K : Set Plane) (hK : Body K) (u : Field)
    {a : ℝ} (ha : 0 < a) (hu : Solenoidal (exterior K a) u) :
    Solenoidal Kᶜ (fun y => u (a • y)) :=
  solenoidal_dilate_compact K hK.2.2.1 u ha hu

end Finn.SpatialScale
