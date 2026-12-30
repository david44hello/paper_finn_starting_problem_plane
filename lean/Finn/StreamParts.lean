-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StreamBuild
public import Finn.PlaneUnique

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution Pointwise
namespace Finn.StreamParts

open Vorticity PlaneUnique

/-! Integration by parts between a weak stream function and a bounded,
compactly supported divergence pair. Convolve the pair so that each
component is an admissible whole-plane test for the weak stream law. -/

variable {u B : Field} {ψ f g k : Scalar}

private theorem local_rotated (hu : LocallyIntegrable u) (i : Fin 2) :
    LocallyIntegrable (fun y => U (u y) i) := by
  have h (j : Fin 2) : LocallyIntegrable (component u j) := by
    intro x
    obtain ⟨s, hs, hi⟩ := hu x
    exact ⟨s, hs, hi.eval_piLp j⟩
  by_cases hi : i = 0
  · simp only [U, ite_eq_left hi]
    exact (h 1).neg
  · simp only [U, ite_eq_right hi]
    exact h 0

private theorem compact_component (hc : HasCompactSupport B) (i : Fin 2) :
    HasCompactSupport (component B i) :=
  hc.comp_left (g := fun v : Vec => v i) rfl

private theorem regularize_test (hf : LocallyIntegrable f) (hc : HasCompactSupport f)
    (hk : SmoothTest univ k) : SmoothTest univ (regularize f k) :=
  ⟨hk.2.1.contDiff_convolution_right _ hf hk.1,
    hc.convolution _ hk.2.1, subset_univ _⟩

/-- Reflection in the divergence test contributes the minus sign. -/
private theorem regularize_div (hf : LocallyIntegrable f)
    (hB : ∀ i, LocallyIntegrable (component B i)) (hd : DivPrimitive f B)
    (hk : SmoothTest univ k) (x : Plane) :
    regularize f k x = ∑ i, Dx i (regularize (component B i) k) x := by
  have ht := reflect_test hk x
  have h := (hd _ ht).2
  have hi (i : Fin 2) : Integrable (fun y => B y i * Dx i (fun z => k (x - z)) y) :=
    integrable_mul_Dx (hB i) ht i
  have he (i : Fin 2) :
      (∫ y, B y i * Dx i (fun z => k (x - z)) y) =
        -Dx i (regularize (component B i) k) x := by
    rw [deriv_regularize (hB i) hk, regularize, convolution_mul, ← integral_neg]
    simp_rw [Dx_reflect hk, mul_neg]
    rfl
  have hj : Integrable (fun y => f y * k (x - y)) :=
    hf.integrable_smul_right_of_hasCompactSupport ht.1.continuous ht.2.1
  rw [integral_add hj
    (integrable_finsetSum _ (fun i _ => hi i)), integral_finsetSum _ (fun i _ => hi i)] at h
  simp_rw [he, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

private theorem regularize_parts (hψ : LocallyIntegrable ψ) (hw : StreamBuild.Weak u ψ)
    (hf : LocallyIntegrable f) (hc : HasCompactSupport B)
    (hB : ∀ i, LocallyIntegrable (component B i)) (hd : DivPrimitive f B)
    (hk : SmoothTest univ k) :
    (∫ y, ψ y * regularize f k y) =
      ∑ i, ∫ y, U (u y) i * regularize (component B i) k y := by
  have ht (i : Fin 2) := regularize_test (hB i) (compact_component hc i) hk
  simp_rw [regularize_div hf hB hd hk, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_mul_Dx hψ (ht i) i)]
  exact Finset.sum_congr rfl fun i _ => hw i _ (ht i)

private def bump (n : ℕ) : ContDiffBump (0 : Plane) :=
  let r := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

private def kernel (n : ℕ) : Scalar := (bump n).normed volume

private theorem kernel_test (n : ℕ) : SmoothTest univ (kernel n) :=
  ⟨(bump n).contDiff_normed, (bump n).hasCompactSupport_normed, subset_univ _⟩

private theorem regularize_ae (hf : LocallyIntegrable f) :
    ∀ᵐ x ∂volume, Tendsto (fun n => regularize f (kernel n) x) atTop (𝓝 (f x)) := by
  have h₁ : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h₂ : ∀ᶠ n in atTop, (bump n).rOut ≤ 2 * (bump n).rIn := by
    filter_upwards with n
    simp only [bump]
    exact le_of_eq (by ring)
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    h₁ h₂ hf] with x hx
  refine hx.congr fun n => ?_
  rw [convolution_lsmul_swap, regularize, convolution_mul]
  simp only [kernel, smul_eq_mul, mul_comm]

private theorem regularize_bound {C : ℝ} (hf : ∀ᵐ y ∂volume, ‖f y‖ ≤ C)
    (n : ℕ) (x : Plane) : ‖regularize f (kernel n) x‖ ≤ C := by
  have hi : Integrable (fun y => C * kernel n (x - y)) :=
    ((integrable_comp_sub_left (kernel n) x).mpr (bump n).integrable_normed).const_mul C
  rw [regularize, convolution_mul]
  calc
    _ ≤ ∫ y, C * kernel n (x - y) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [hf] with y hy
      have hn : 0 ≤ kernel n (x - y) := (bump n).nonneg_normed _
      rw [norm_mul, Real.norm_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right hy hn
    _ = C := by
      rw [integral_const_mul, integral_sub_left_eq_self (kernel n) volume x,
        kernel, (bump n).integral_normed, mul_one]

private theorem regularize_support (f : Scalar) (n : ℕ) :
    Function.support (regularize f (kernel n)) ⊆
      tsupport f + Metric.closedBall (0 : Plane) 1 := by
  unfold regularize
  refine (support_convolution_subset _).trans (add_subset_add subset_closure ?_)
  rw [kernel, (bump n).support_normed_eq]
  apply Metric.ball_subset_closedBall.trans
  apply Metric.closedBall_subset_closedBall
  change 1 / ((n : ℝ) + 1) ≤ 1
  exact div_le_self zero_le_one (by simp)

/-- All the mollifications live in a common compact enlargement of the
support, where the other factor needs only local integrability. -/
private theorem pairing_limit (hg : LocallyIntegrable g) (hf : MemLp f ⊤ volume)
    (hc : HasCompactSupport f) :
    Integrable (fun y => g y * f y) ∧
    Tendsto (fun n => ∫ y, g y * regularize f (kernel n) y) atTop
      (𝓝 (∫ y, g y * f y)) := by
  let C := (eLpNormEssSup f volume).toReal
  have hC : ∀ᵐ y ∂volume, ‖f y‖ ≤ C := by
    have ht := (memLp_exponent_top hf.aestronglyMeasurable).mp hf
    filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with y hy
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono ht.ne hy
  let K := tsupport f + Metric.closedBall (0 : Plane) 1
  have hK : IsCompact K := hc.isCompact.add (isCompact_closedBall _ _)
  have hs : Function.support f ⊆ K :=
    fun y hy => ⟨y, subset_tsupport f hy, 0, by simp, add_zero y⟩
  let bound := fun y => ‖K.indicator g y‖ * C
  have hi : Integrable bound :=
    ((hg.integrableOn_isCompact hK).integrable_indicator hK.measurableSet).norm.mul_const C
  have hdom {w : Scalar} (hw : Function.support w ⊆ K) (y : Plane) (hy : ‖w y‖ ≤ C) :
      ‖g y * w y‖ ≤ bound y := by
    by_cases h : y ∈ K
    · rw [norm_mul, show bound y = ‖g y‖ * C by simp [bound, h]]
      exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    · have hw0 : w y = 0 := by_contra fun hn => h (hw hn)
      simp [bound, h, hw0]
  have hl := hf.locallyIntegrable (by simp)
  refine ⟨hi.mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (hC.mono (fun y hy => hdom hs y hy)), ?_⟩
  apply tendsto_integral_of_dominated_convergence bound _ hi
  · exact fun n => ae_of_all _ fun y =>
      hdom (regularize_support f n) y (regularize_bound hC n y)
  · filter_upwards [regularize_ae hl] with y hy
    exact tendsto_const_nhds.mul hy
  · exact fun n => hg.aestronglyMeasurable.mul
      (regularize_test hl hc (kernel_test n)).1.continuous.aestronglyMeasurable

/-- Extend the weak stream law to bounded compactly supported divergence pairs. -/
theorem divParts : StreamBuild.DivParts := by
  intro u hu ψ hψ hw f hf hbound B hc hB hd hfc
  obtain ⟨C, hC⟩ := hbound
  have hf' : MemLp f ⊤ volume :=
    memLp_top_of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hb (i : Fin 2) : MemLp (component B i) ⊤ volume := hB.eval_piLp i
  have hl (i : Fin 2) := (hb i).locallyIntegrable (by simp)
  have hleft := pairing_limit hψ hf' hfc
  have hright (i : Fin 2) := pairing_limit (local_rotated hu i) (hb i) (compact_component hc i)
  refine ⟨hleft.1, ?_⟩
  change (∫ y, ψ y * f y) = ∫ y, ∑ i, U (u y) i * component B i y
  rw [integral_finsetSum _ (fun i _ => (hright i).1)]
  have he (n : ℕ) := regularize_parts hψ hw hf.locallyIntegrable hc hl hd (kernel_test n)
  exact tendsto_nhds_unique (hleft.2.congr he)
    (tendsto_finsetSum Finset.univ (fun i _ => (hright i).2))

end Finn.StreamParts
