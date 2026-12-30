-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DirichletGrowth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Dirichlet

open Finn.Geometry Vorticity

/-! The cutoff is obtained by dilating one fixed function. Factoring
η² before doing any estimates avoids division on the zero set of η. -/

def first (η : Scalar) (i : Fin 2) : Scalar := (4:ℝ) • (η * Dx i η)

def second (η : Scalar) (i j : Fin 2) : Scalar :=
  (12:ℝ) • (Dx i η * Dx j η) + (4:ℝ) • (η * Dx i (Dx j η))

structure Cut (η : Scalar) (R B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  values : ∀ y, η y ∈ Icc 0 1
  one : ∀ y ∈ disk R, η y = 1
  support : tsupport η ⊆ disk (2*R)
  slope : ∀ i y, ‖first η i y‖ ≤ B / R
  curvature : ∀ i j y, ‖second η i j y‖ ≤ B / R^2

variable {η : Scalar} {R B : ℝ}

theorem first_smooth (h : ContDiff ℝ ∞ η) (i : Fin 2) :
    ContDiff ℝ ∞ (first η i) :=
  (h.mul (smooth_Dx h i)).const_smul (4:ℝ)

theorem second_smooth (h : ContDiff ℝ ∞ η) (i j : Fin 2) :
    ContDiff ℝ ∞ (second η i j) :=
  (((smooth_Dx h i).mul (smooth_Dx h j)).const_smul (12:ℝ)).add
    ((h.mul (smooth_Dx (smooth_Dx h j) i)).const_smul (4:ℝ))

theorem Dx_four (h : ContDiff ℝ ∞ η) (i : Fin 2) :
    Dx i (η^4) = η^2 * first η i := by
  rw [show η^4 = η * η * η * η by ring, Dx_mul (g := η * η * η) ((h.mul h).mul h) h,
    Dx_mul (g := η * η) (h.mul h) h, Dx_mul h h]
  funext y
  simp [first]
  ring

theorem Dx_Dx_four (h : ContDiff ℝ ∞ η) (i j : Fin 2) :
    Dx i (Dx j (η^4)) = η^2 * second η i j := by
  rw [Dx_four h j, Dx_mul (g := η ^ 2) (h.pow 2) (first_smooth h j), second, first, sq,
    Dx_scale (g := η * Dx j η) (h.mul (smooth_Dx h j)), Dx_mul h (smooth_Dx h j), Dx_mul h h]
  funext y
  simp
  ring

private def dilate (c : ℝ) (f : Scalar) : Scalar := fun y => f (c • y)

private theorem Dx_dilate {f : Scalar} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin 2) :
    Dx i (dilate c f) = c • dilate c (Dx i f) := by
  funext y
  have hd := ((hf.differentiable (by simp) (c • y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul c)).fderiv
  change fderiv ℝ (f ∘ fun z => c • z) y (axis i) = _
  simp [hd, dilate, Dx]

private theorem first_dilate (h : ContDiff ℝ ∞ η) (c : ℝ) (i : Fin 2) (y : Plane) :
    first (dilate c η) i y = c * first η i (c • y) := by
  unfold first
  rw [Dx_dilate h]
  simp [dilate]
  ring

private theorem second_dilate (h : ContDiff ℝ ∞ η) (c : ℝ) (i j : Fin 2) (y : Plane) :
    second (dilate c η) i j y = c^2 * second η i j (c • y) := by
  have hd : ContDiff ℝ ∞ (dilate c (Dx j η)) := (smooth_Dx h j).comp (contDiff_id.const_smul c)
  unfold second
  rw [Dx_dilate h c j, Dx_scale hd, Dx_dilate (smooth_Dx h j), Dx_dilate h c i]
  simp [dilate]
  ring

private theorem radius_smul {c : ℝ} (hc : 0 ≤ c) (y : Plane) :
    radius (c • y) = c * radius y := by
  change Real.sqrt ((c * y.1)^2 + (c * y.2)^2) = c * radius y
  rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  rfl

theorem first_out {y : Plane} (hy : y ∉ tsupport η) (i : Fin 2) : first η i y = 0 := by
  simp [first, image_eq_zero_of_notMem_tsupport hy]

theorem second_out {y : Plane} (hy : y ∉ tsupport η) (i j : Fin 2) : second η i j y = 0 := by
  simp [second, image_eq_zero_of_notMem_tsupport hy, Dx, fderiv_of_notMem_tsupport ℝ hy]

private theorem base_bound (h : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ i y, ‖first η i y‖ ≤ B) ∧ (∀ i j y, ‖second η i j y‖ ≤ B) := by
  let F := fun y => ∑ i, (‖first η i y‖ + ∑ j, ‖second η i j y‖)
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    (first_smooth h i).continuous.norm.add
      (continuous_finsetSum _ fun j _ => (second_smooth h i j).continuous.norm)
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hF.continuousOn
  have hi (i : Fin 2) (y : Plane) : ‖first η i y‖ + ∑ j, ‖second η i j y‖ ≤ max B 0 := by
    by_cases hy : y ∈ tsupport η
    · have hb := (le_abs_self _).trans (hB y hy)
      exact (Finset.single_le_sum (f := fun k => ‖first η k y‖ + ∑ j, ‖second η k j y‖)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans (hb.trans (le_max_left _ _))
    · simp [first_out hy, second_out hy]
  exact ⟨max B 0, le_max_right _ _, fun i y =>
    (le_add_of_nonneg_right (by positivity)).trans (hi i y), fun i j y =>
    (Finset.single_le_sum (f := fun k => ‖second η i k y‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (hi i y))⟩

private theorem tight_cut : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R →
    ∃ η, Cut η R B ∧ tsupport η ⊆ closedDisk (R * (3/2)) := by
  obtain ⟨f,hf,hr,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (show IsOpen (disk (3/2)) from isOpen_lt continuous_radius continuous_const)
    (isCompact_closedDisk 1).isClosed
    (fun _ hy => lt_of_le_of_lt hy (by norm_num : (1:ℝ) < 3/2))
  have hsf : tsupport f ⊆ closedDisk (3/2) := by
    rw [tsupport,hs]
    exact closure_minimal (fun x hy => show radius x ≤ 3/2 from le_of_lt hy) (isCompact_closedDisk _).isClosed
  obtain ⟨B,hB,hd,hdd⟩ := base_bound hf
    ((isCompact_closedDisk _).of_isClosed_subset (isClosed_tsupport _) hsf)
  refine ⟨B,hB,fun R hR => ?_⟩
  have ht : tsupport (dilate R⁻¹ f) ⊆ closedDisk (R*(3/2)) := by
    refine closure_minimal ?_ (isCompact_closedDisk _).isClosed
    intro y hy
    have hb : radius (R⁻¹ • y) ≤ 3/2 := hsf (subset_closure hy)
    rwa [radius_smul (by positivity), inv_mul_le_iff₀ hR] at hb
  refine ⟨dilate R⁻¹ f, ⟨hf.comp (contDiff_id.const_smul R⁻¹),
    fun y => hr (mem_range_self _), fun y hy => ?_, ?_, fun i y => ?_, fun i j y => ?_⟩,ht⟩
  · apply (ho _).mp
    change radius (R⁻¹ • y) ≤ 1
    rw [radius_smul (by positivity), inv_mul_le_iff₀ hR, mul_one]
    exact le_of_lt hy
  · exact fun _ hy => lt_of_le_of_lt (ht hy) (by linarith : R*(3/2) < 2*R)
  · rw [first_dilate hf, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hd _ _) (by positivity)
  · rw [second_dilate hf, norm_mul, Real.norm_of_nonneg (sq_nonneg R⁻¹), inv_pow,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hdd _ _ _) (by positivity)

theorem exists_cut : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∃ η, Cut η R B := by
  obtain ⟨B,hB,h⟩ := tight_cut
  exact ⟨B,hB,fun R hr => (h R hr).imp fun _ hh => hh.1⟩

/-- A little room inside the support disk makes the test constant on a
neighborhood of the fixed inner region even at the endpoint R = 2. -/
theorem cut_with_margin : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 2 ≤ R →
    ∃ η, Cut η R B ∧ Cut η (R + 1/2) B := by
  obtain ⟨B,hB,h⟩ := tight_cut
  refine ⟨B,hB,fun R hr => ?_⟩
  obtain ⟨η,hη,hs⟩ := h (R+1/2) (by linarith)
  have hp : 0 < R := by linarith
  have hle : R ≤ R+1/2 := by linarith
  refine ⟨η,⟨hη.smooth,hη.values,fun y hy => hη.one y (lt_of_lt_of_le hy hle),
    fun y hy => lt_of_le_of_lt (hs hy) (by linarith : (R+1/2)*(3/2) < 2*R),
    fun i y => (hη.slope i y).trans ?_, fun i j y => (hη.curvature i j y).trans ?_⟩,hη⟩
  · exact div_le_div_of_nonneg_left hB hp hle
  · exact div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hp.le hle 2)

theorem Cut.compact (h : Cut η R B) : HasCompactSupport η :=
  (isCompact_closedDisk (2*R)).of_isClosed_subset (isClosed_tsupport _)
    (fun x hy => show radius x ≤ 2*R from le_of_lt (h.support hy))

theorem Cut.agree (h : Cut η R B) (ψ : Scalar) {x : Plane} (hx : x ∈ disk R) :
    η^4 * ψ =ᶠ[𝓝 x] ψ := by
  filter_upwards [(isOpen_lt continuous_radius continuous_const).mem_nhds hx] with z hz
  simp [h.one z hz]

end Finn.Dirichlet
