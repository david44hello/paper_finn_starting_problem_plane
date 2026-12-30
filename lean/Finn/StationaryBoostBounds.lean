-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StationaryBoostFormula

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryBoost.Interior

/-! A spatial derivative of an average costs one inverse radius, but it
annihilates constants. This gives a uniform integrable majorant in the
square-root radius for half-Hölder data. -/

variable {A m : Field} {x : Plane} {s t C : ℝ}

def size (m : Field) : ℝ := ∫ z, ‖m z‖
def dsize (m : Field) : ℝ := size (Dx 0 m) + size (Dx 1 m)

theorem size_nonneg (m) : 0 ≤ size m := integral_nonneg fun _ => norm_nonneg _
theorem dsize_nonneg (m) : 0 ≤ dsize m := add_nonneg (size_nonneg _) (size_nonneg _)

theorem sample_bound (hm : SmoothTest unitDisk m)
    (h : ∀ z ∈ unitDisk, ‖A (x + s • z)‖ ≤ C) :
    ‖sample A m x s‖ ≤ C * size m := by
  have hi := (hm.1.continuous.integrable_of_hasCompactSupport (μ := volume) hm.2.1).norm
  unfold size sample
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ unitDisk
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h z hz) (norm_nonneg _))
  · simp [image_eq_zero_of_notMem_tsupport (mt (@hm.2.2 z) hz)]

private theorem cancellation (hA : Continuous A) (hm : SmoothTest unitDisk m)
    (i : Fin 2) (x : Plane) (s : ℝ) (c : Vec) :
    sample A (Dx i m) x s = sample (fun y => A y - c) (Dx i m) x s := by
  have ht : SmoothTest univ m := ⟨hm.1,hm.2.1,subset_univ _⟩
  have hd := Dirichlet.test_Dx ht i
  have hh : (∫ z, inner ℝ c (Dx i m z)) = 0 := by
    have h := Dirichlet.parts_dot (contDiff_const (c := c)) ht i
    simpa [Dx, eq_comm] using h
  have hc : Continuous (fun z : Plane => A (x + s • z)) :=
    hA.comp (show Continuous (fun z : Plane => x + s • z) by fun_prop)
  simp only [sample, inner_sub_left]
  rw [integral_sub (Dirichlet.int_dot hc hd) (Dirichlet.int_dot (continuous_const (y := c)) hd),
    hh, sub_zero]

def differential (A m : Field) (x : Plane) (s : ℝ) : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-s⁻¹ * sample A (Dx 0 m) x s) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-s⁻¹ * sample A (Dx 1 m) x s)

theorem differential_cont (hA : Continuous A) (hm : SmoothTest unitDisk m) (s : ℝ) :
    Continuous (fun x => differential A m x s) := by
  have h (i) : Continuous (fun x => -s⁻¹ * sample A (Dx i m) x s) :=
    continuous_const.mul ((sample_cont hA (testDx hm i)).comp (continuous_id.prodMk continuous_const))
  let L := StrongDual.smulRightL ℝ Plane ℝ
  exact ((L (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp (h 0)).add
    ((L (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp (h 1))

theorem differential_bound (hA : Continuous A) (hm : SmoothTest unitDisk m) (hs : 0 < s)
    (hC : 0 ≤ C) (c : Vec) (h : ∀ z ∈ unitDisk, ‖A (x + s • z) - c‖ ≤ C) :
    ‖differential A m x s‖ ≤ s⁻¹ * (C * dsize m) := by
  have hb (i) : ‖-s⁻¹ * sample A (Dx i m) x s‖ ≤ s⁻¹ * (C * size (Dx i m)) := by
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      cancellation hA hm i x s c]
    exact mul_le_mul_of_nonneg_left (sample_bound (A := fun y => A y - c) (testDx hm i) h)
      (inv_nonneg.mpr hs.le)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (inv_nonneg.mpr hs.le)
    (mul_nonneg hC (dsize_nonneg m)))
  intro v
  change ‖v.1 * _ + v.2 * _‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul v.1,norm_mul v.2]
  refine (add_le_add (mul_le_mul (norm_fst_le v) (hb 0) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le v) (hb 1) (norm_nonneg _) (norm_nonneg _))).trans ?_
  unfold dsize
  exact le_of_eq (by ring)

def slope (A m : Field) (x : Plane) (t : ℝ) : Plane →L[ℝ] ℝ :=
  (2*t) • differential A m x (t^2)

theorem layer_derivative (hA : Continuous A) (hc : HasCompactSupport A)
    (hm : SmoothTest unitDisk m) (x : Plane) (ht : 0 < t) :
    HasFDerivAt (fun y => layer A m y t) (slope A m x t) x :=
  (sample_derivative hA hc hm x (pow_pos ht 2)).const_smul (2*t)

theorem slope_bound (hA : Continuous A) (hm : SmoothTest unitDisk m) (ht : 0 < t)
    (hC : 0 ≤ C) (c : Vec) (h : ∀ z ∈ unitDisk, ‖A (x + t^2 • z) - c‖ ≤ C) :
    ‖slope A m x t‖ ≤ 2 * C * dsize m / t := by
  rw [slope, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*t)]
  refine (mul_le_mul_of_nonneg_left (differential_bound hA hm (pow_pos ht 2) hC c h)
    (by positivity : 0 ≤ 2*t)).trans ?_
  exact le_of_eq (by field_simp)

theorem slope_measurable (hA : Continuous A) (hm : SmoothTest unitDisk m) (x : Plane) :
    Measurable (slope A m x) := by
  have h (i) : Measurable (fun t : ℝ => -(t^2)⁻¹ * sample A (Dx i m) x (t^2)) :=
    (measurable_id.pow_const 2).inv.neg.mul ((sample_cont hA (testDx hm i)).comp
      (continuous_const.prodMk (continuous_id.pow 2))).measurable
  let L := StrongDual.smulRightL ℝ Plane ℝ
  exact (measurable_const.mul measurable_id).smul
    (((L (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.measurable.comp (h 0)).add
      ((L (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.measurable.comp (h 1)))

theorem sample_one (hA : Continuous A) (hc : HasCompactSupport A)
    (hm : SmoothTest unitDisk m) (hs : 0 < s) :
    ContDiff ℝ 1 (fun x => sample A m x s) := by
  rw [contDiff_one_iff_fderiv]
  exact ⟨fun x => (sample_derivative hA hc hm x hs).differentiableAt,
    (differential_cont hA hm s).congr fun x => (sample_derivative hA hc hm x hs).fderiv.symm⟩

/-- Subtracting the value at the center gains the square root of the
radius. The resulting bound is independent of the integration variable. -/
theorem potential_one {Ω : Set Plane} {R : ℝ} (ho : IsOpen Ω) (hA : Continuous A)
    (hc : HasCompactSupport A) (hm : SmoothTest unitDisk m) (hC : 0 ≤ C)
    (h : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 R, ∀ z ∈ unitDisk, ‖A (x + t^2 • z) - A x‖ ≤ C*t) :
    ContDiffOn ℝ 1 (potential A m R) Ω := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 R)
  let B := 2 * C * dsize m
  have hi : Integrable (fun _ => B) μ := integrableOn_const (by finiteness)
  have hb : ∀ᵐ t ∂μ, ∀ x ∈ Ω, ‖slope A m x t‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
    refine (slope_bound hA hm ht.1 (mul_nonneg hC ht.1.le) (A x) (h x hx t ht)).trans ?_
    unfold B
    exact le_of_eq (by have := ht.1; field_simp)
  have hm' (x) : AEStronglyMeasurable (slope A m x) μ :=
    (slope_measurable hA hm x).aestronglyMeasurable
  have hd (x : Plane) (hx : x ∈ Ω) : HasFDerivAt (potential A m R)
      (∫ t, slope A m x t ∂μ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := layer A m)
      (F' := slope A m) (ho.mem_nhds hx)
      (Eventually.of_forall fun y => (layer_cont hA hm y).aestronglyMeasurable)
      ((layer_cont hA hm x).intervalIntegrable 0 R).1 (hm' x) hb hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y _
    exact layer_derivative hA hc hm y ht.1
  have hcont : ContinuousOn (fun x => ∫ t, slope A m x t ∂μ) Ω := by
    refine continuousOn_of_dominated (F := slope A m) (fun x _ => hm' x)
      (fun x hx => hb.mono fun _ ht => ht x hx) hi (ae_of_all _ fun t => ?_)
    exact ((differential_cont hA hm (t^2)).const_smul (2*t)).continuousOn
  rw [← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_fderiv_of_isOpen ho, contDiffOn_zero]
  exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp,
    hcont.congr fun x hx => (hd x hx).fderiv⟩

def Half (f : Plane → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖f x - f y‖ ≤ C * Real.sqrt (dist x y)

/-- Interpolate the size estimate O(t) with the Lipschitz estimate O(1/t).
This argument needs only bounded stress. -/
private theorem layer_half (hA : Continuous A) (hc : HasCompactSupport A)
    (hm : SmoothTest unitDisk m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ∀ t > (0:ℝ),
      ‖layer A m x t - layer A m y t‖ ≤ K * Real.sqrt (dist x y) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hA
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h₀ := size_nonneg m
  have h₁ := dsize_nonneg m
  let M := 4 * B * size m
  let D := 2 * B * dsize m
  have hM : 0 ≤ M := by unfold M; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨M+D,add_nonneg hM hD,fun x y t ht => ?_⟩
  by_cases h : t ≤ Real.sqrt (dist x y)
  · have hval (z) : ‖layer A m z t‖ ≤ 2*t * (B * size m) := by
      rw [layer,norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*t)]
      exact mul_le_mul_of_nonneg_left (sample_bound hm (fun _ _ => hB _)) (by positivity)
    refine (norm_sub_le _ _).trans ((add_le_add (hval x) (hval y)).trans ?_)
    rw [show 2*t * (B * size m) + 2*t * (B * size m) = M*t by unfold M; ring]
    exact mul_le_mul (le_add_of_nonneg_right hD) h ht.le (add_nonneg hM hD)
  · have hs (z) : ‖slope A m z t‖ ≤ D / t := by
      apply slope_bound hA hm ht hb 0
      intro w _
      rw [sub_zero]
      exact hB _
    have he := (convex_univ (𝕜 := ℝ) (E := Plane)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => layer A m z t) (f' := fun z => slope A m z t)
      (fun z _ => (layer_derivative hA hc hm z ht).hasFDerivWithinAt) (fun z _ => hs z)
      (mem_univ y) (mem_univ x)
    rw [← dist_eq_norm x y] at he
    refine he.trans ?_
    calc
      D / t * dist x y = D * (Real.sqrt (dist x y) / t) * Real.sqrt (dist x y) := by
        rw [div_mul_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div, mul_assoc D (Real.sqrt _),
          ← sq, Real.sq_sqrt dist_nonneg]
      _ ≤ (M+D) * Real.sqrt (dist x y) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact (mul_le_of_le_one_right hD ((div_le_one ht).mpr (le_of_not_ge h))).trans
          (le_add_of_nonneg_left hM)

theorem sample_half {R : ℝ} (hA : Continuous A) (hc : HasCompactSupport A)
    (hm : SmoothTest unitDisk m) (hR : 0 < R) : Half (fun x => sample A m x (R^2)) := by
  obtain ⟨K,hK,h⟩ := layer_half hA hc hm
  refine ⟨K / (2*R),by positivity,fun x y => ?_⟩
  have hxy := h x y R hR
  rw [layer,layer,← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*R)] at hxy
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  exact hxy

theorem potential_half {R : ℝ} (hA : Continuous A) (hc : HasCompactSupport A)
    (hm : SmoothTest unitDisk m) (hR : 0 < R) : Half (potential A m R) := by
  obtain ⟨K,hK,h⟩ := layer_half hA hc hm
  refine ⟨R*K,by positivity,fun x y => ?_⟩
  have hi (z) := ((layer_cont hA hm z).intervalIntegrable (μ := volume) 0 R).1
  rw [potential,potential,← integral_sub (hi x) (hi y)]
  have hb : IntegrableOn (fun _ => K * Real.sqrt (dist x y)) (Ioc 0 R) :=
    integrableOn_const (by finiteness)
  refine (norm_integral_le_of_norm_le hb ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact h x y t ht.1
  · rw [setIntegral_const,Real.volume_real_Ioc_of_le hR.le,sub_zero,smul_eq_mul,mul_assoc]

end Finn.StationaryBoost.Interior
