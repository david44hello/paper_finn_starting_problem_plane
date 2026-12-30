-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CapacityFree

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.Capacity

open Finn.Adjoint

/-! Spatial and positive-time regularity of the actual Gaussian. Differentiating
the average of translates moves spatial derivatives onto the initial test. -/

variable {g : Field} {s : ℝ}

theorem heat_joint (hg : SmoothTest {0}ᶜ g) :
    ContDiffOn ℝ ∞ (Function.uncurry (heat g)) (Ioi (0 : ℝ) ×ˢ univ) := by
  let U := Ioi (0 : ℝ) ×ˢ (univ : Set Plane)
  let F := fun (p : ℝ × Plane) (z : Plane) => heatDensity p.1 (p.2 - z) • g z
  have hs : IsCompact (tsupport g) := hg.2.1
  have ho : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hc : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ tsupport g) := by
    have hq : ∀ y : Plane, radius y ^ 2 = y.1 ^ 2 + y.2 ^ 2 :=
      fun y => Real.sq_sqrt (by positivity)
    have hker : ContDiffOn ℝ ∞ (fun p : (ℝ × Plane) × Plane =>
        heatDensity p.1.1 (p.1.2 - p.2)) (U ×ˢ tsupport g) := by
      simp only [heatDensity, hq]
      have hp : ∀ p ∈ U ×ˢ tsupport g, 0 < p.1.1 := fun _ h => h.1.1
      fun_prop (disch := intros; have := hp _ (by assumption); positivity)
    have hg' : ContDiff ℝ ∞ (fun p : (ℝ × Plane) × Plane => g p.2) := hg.1.comp contDiff_snd
    exact hker.smul hg'.contDiffOn
  have h := ContDiffOn.parametric_integral (μ := volume) (f := F) ho hs
    (Subset.rfl) hc hs.measure_lt_top.ne
  refine h.congr fun p hp => ?_
  change heat g p.1 p.2 = _
  rw [heat, ite_eq_right (ne_of_gt hp.1)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  simp [F, image_eq_zero_of_notMem_tsupport hz]

@[simp] theorem heat_zero (g : Field) : heat g 0 = g := by ext; simp [heat]

theorem heat_smooth (hg : SmoothTest {0}ᶜ g) (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (heat g s) := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simpa using hg.1
  · apply contDiffOn_univ.mp
    exact (heat_joint hg).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ _ => ⟨h, mem_univ _⟩)

theorem heat_eq_average (hs : 0 < s) (g : Field) (y : Plane) :
    heat g s y = ∫ z, g (y - z) ∂heatMeasure s := by
  rw [heat, ite_eq_right hs.ne', integral_heatMeasure hs,
    ← integral_sub_left_eq_self (fun z => heatDensity s (y - z) • g z) volume y]
  simp only [sub_sub_cancel]

private theorem int_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : 0 < s) (y : Plane) :
    Integrable (fun z => f (y - z)) (heatMeasure s) := by
  let _ := probability_heatMeasure hs
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  exact Integrable.of_bound (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    C (ae_of_all _ fun _ => hC _)

theorem heat_fderiv (hg : SmoothTest {0}ᶜ g) (hs : 0 < s) (y : Plane) :
    fderiv ℝ (heat g s) y = ∫ z, fderiv ℝ g (y - z) ∂heatMeasure s := by
  let _ := probability_heatMeasure hs
  have hd := hg.1.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hg.2.1.fderiv ℝ).exists_bound_of_continuous hd
  rw [funext (heat_eq_average hs g)]
  refine HasFDerivAt.fderiv (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => g (y - z)) (F' := fun y z => fderiv ℝ g (y - z)) (bound := fun _ => C)
    univ_mem (Eventually.of_forall (fun x => (int_shift hg.1.continuous hg.2.1 hs x).1))
    (int_shift hg.1.continuous hg.2.1 hs y) (int_shift hd (hg.2.1.fderiv ℝ) hs y).1
    (ae_of_all _ fun _ _ _ => hC _) (integrable_const _) ?_)
  refine ae_of_all _ fun z x _ => ?_
  simpa using! ((hg.1.differentiable (by simp) (x-z)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z))

private def tracePlane : (Plane →L[ℝ] Vec) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.apply ℝ Vec (axis 0)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.apply ℝ Vec (axis 1))

private theorem tracePlane_eq (v : Field) (y : Plane) :
    tracePlane (fderiv ℝ v y) = divV v y := by
  rw [divV, Fin.sum_univ_two]
  rfl

theorem heat_div (hg : SmoothTest {0}ᶜ g) (hd : ∀ y, divV g y = 0)
    (hs : 0 ≤ s) (y : Plane) : divV (heat g s) y = 0 := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simpa using hd y
  · rw [← tracePlane_eq, heat_fderiv hg h,
      ← tracePlane.integral_comp_comm
        (int_shift (hg.1.continuous_fderiv (by simp)) (hg.2.1.fderiv ℝ) h y)]
    simp [tracePlane_eq, hd]

private theorem average_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    {C : ℝ} (hf : ∀ z, ‖f z‖ ≤ C) (hs : 0 < s) (y : Plane) :
    ‖∫ z, f (y - z) ∂heatMeasure s‖ ≤ C := by
  let _ := probability_heatMeasure hs
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => hf (y - z))).trans_eq ?_
  simp

theorem heat_bound (hg : SmoothTest {0}ᶜ g) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ s ≥ 0, ∀ y, ‖heat g s y‖ ≤ C) ∧
      ∀ s ≥ 0, ∀ y, ‖fderiv ℝ (heat g s) y‖ ≤ C := by
  obtain ⟨A, hA⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  obtain ⟨B, hB⟩ := (hg.2.1.fderiv ℝ).exists_bound_of_continuous (hg.1.continuous_fderiv (by simp))
  refine ⟨max A B, ((norm_nonneg _).trans (hA 0)).trans (le_max_left ..), ?_, ?_⟩
  · intro s hs y
    apply le_max_of_le_left
    rcases hs.eq_or_lt with h | h
    · rw [← h, heat_zero]
      exact hA _
    · rw [heat_eq_average h]
      exact average_bound hA h y
  · intro s hs y
    apply le_max_of_le_right
    rcases hs.eq_or_lt with h | h
    · rw [← h, heat_zero]
      exact hB _
    · rw [heat_fderiv hg h]
      exact average_bound hB h y

end Finn.Capacity
