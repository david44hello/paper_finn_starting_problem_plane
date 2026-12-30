-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.StokesColumnProofMollify
public import Finn.Poincare
public import Finn.DualMildSpace
public import Finn.FarSourceFlux
public import Finn.PlaneUnique

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Convolution
namespace Finn.GraphMollify

open StokesColumnProof ContinuousLinearMap

/-! Mollification of the whole-plane zero extension. The same reflected
kernel tests the divergence equation and each column of the weak gradient.
We keep a neighborhood of the prescribed compact set free of support. -/

variable {Ω C : Set Plane} {v : Field} {D : Force}

section Kernel

variable (b : ContDiffBump (0 : Plane))

private theorem kernel_test : SmoothTest univ (b.normed volume) :=
  ⟨b.contDiff_normed,b.hasCompactSupport_normed,subset_univ _⟩

private theorem derivative (hv : LocallyIntegrable v) (x : Plane) (i : Fin 2) :
    Dx i (mollify b v) x = ∫ y, Dx i (b.normed volume) (x-y) • v y := by
  let L : Vec →L[ℝ] ℝ →L[ℝ] Vec := (lsmul ℝ ℝ).flip
  have hc := b.hasCompactSupport_normed (μ := volume)
  have hk : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  unfold Dx mollify
  rw [← convolution_flip, (hc.hasFDerivAt_convolution_right L hv hk x).fderiv,
    convolution_precompR_apply L hv (hc.fderiv ℝ) (hk.continuous_fderiv one_ne_zero)]
  rfl

private theorem derivative_integrable (hv : LocallyIntegrable v) (x : Plane) (i : Fin 2) :
    Integrable (fun y => Dx i (b.normed volume) (x-y) • v y) :=
  (b.hasCompactSupport_normed.fderiv_apply ℝ (axis i)).convolutionExists_right
    (lsmul ℝ ℝ (E := Vec)).flip hv (Vorticity.smooth_Dx (kernel_test b).1 i).continuous x

/-- A locally integrable solenoidal field has classically solenoidal mollifications. -/
theorem divergence (hv : LocallyIntegrable v) (hs : Solenoidal univ v) (x : Plane) :
    divV (mollify b v) x = 0 := by
  have ht := hs _ (PlaneUnique.reflect_test (kernel_test b) x)
  simp only [dx, Measure.restrict_univ, PlaneUnique.Dx_reflect (kernel_test b),
    mul_neg, Finset.sum_neg_distrib, integral_neg, neg_eq_zero] at ht
  have hi := derivative_integrable b hv x
  have he (i : Fin 2) : Dx i (mollify b v) x i =
      ∫ y, (Dx i (b.normed volume) (x-y) • v y) i :=
    (congrArg (fun w : Vec => w i) (derivative b hv x i)).trans
      (eval_integral_piLp (hi i).eval_piLp i)
  unfold divV
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => (hi i).eval_piLp i)]
  simpa only [PiLp.smul_apply,smul_eq_mul,mul_comm] using ht

/-- The weak derivative commutes with smoothing in either coordinate. -/
theorem column (hz : ZeroTrace univ v D) (i : Fin 2) :
    Dx i (mollify b v) = mollify b (fun y => D y i) := by
  have hv : MemLp v 2 volume := by simpa [dx] using hz.1
  have hd : MemLp D 2 volume := by simpa [dx] using hz.2.1
  have hv' := hv.locallyIntegrable (by norm_num)
  have hd' := (hd.eval i).locallyIntegrable (by norm_num)
  funext x
  have hi := derivative_integrable b hv' x i
  have hj : Integrable (fun y => b.normed volume (x-y) • D y i) :=
    b.hasCompactSupport_normed.convolutionExists_right
      (lsmul ℝ ℝ (E := Vec)).flip hd' b.continuous_normed x
  rw [derivative b hv', mollify, convolution_lsmul_swap]
  apply ext_inner_left ℝ
  intro c
  rw [← integral_inner hi, ← integral_inner hj]
  have ht := PlaneUnique.reflect_test (kernel_test b) x
  have hc : SmoothTest univ (fun y => b.normed volume (x-y) • c) :=
    ⟨ht.1.smul contDiff_const, ht.2.1.smul_right, subset_univ _⟩
  have he (y : Plane) : Dx i (fun z => b.normed volume (x-z) • c) y =
      -(Dx i (b.normed volume) (x-y) • c) := by
    rw [Dx, fderiv_smul_const (ht.1.differentiable (by simp) y)]
    change Dx i (fun z => b.normed volume (x-z)) y • c = _
    rw [PlaneUnique.Dx_reflect (kernel_test b), neg_smul]
  have h := DualMild.parts hz hc i
  simp only [pairing, dx, Measure.restrict_univ, he, inner_neg_right, integral_neg, neg_neg] at h
  simpa only [real_inner_smul_right, real_inner_comm c] using h.symm

end Kernel

private theorem tensor_bound (hD : MemLp D 2 volume) :
    eLpNorm D 2 volume ≤
      eLpNorm (fun y => D y 0) 2 volume + eLpNorm (fun y => D y 1) 2 volume := by
  rw [← eLpNorm_norm _ (hD.eval 0).aestronglyMeasurable,
    ← eLpNorm_norm _ (hD.eval 1).aestronglyMeasurable]
  refine (eLpNorm_mono hD.aestronglyMeasurable ?_).trans (eLpNorm_add_le one_le_two)
  intro y
  rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  fin_cases i
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

theorem gradient_mem (b : ContDiffBump (0 : Plane)) (hz : ZeroTrace univ v D) :
    MemLp (grad (mollify b v)) 2 volume := by
  have hd : MemLp D 2 volume := by simpa [dx] using hz.2.1
  refine memLp_pi_iff.mpr fun i => ?_
  change MemLp (Dx i (mollify b v)) 2 volume
  rw [column b hz]
  exact mollify_mem b one_le_two (by finiteness) (hd.eval i)

theorem gradient_limit {B : ℕ → ContDiffBump (0 : Plane)}
    (hB : Tendsto (fun n => (B n).rOut) atTop (𝓝 0)) (hz : ZeroTrace univ v D) :
    Tendsto (fun n => eLpNorm (grad (mollify (B n) v) - D) 2 volume) atTop (𝓝 0) := by
  have hd : MemLp D 2 volume := by simpa [dx] using hz.2.1
  have ht (i : Fin 2) :
      Tendsto (fun n => eLpNorm (Dx i (mollify (B n) v) - fun y => D y i) 2 volume)
        atTop (𝓝 0) := by
    simp_rw [fun n => column (B n) hz i]
    exact mollify_limit hB one_le_two (by finiteness) (hd.eval i)
  have h := (ht 0).add (ht 1)
  rw [zero_add] at h
  exact tendsto_const_nhds.squeeze h (fun _ => bot_le) fun n =>
    tensor_bound ((gradient_mem (B n) hz).sub hd)

open Metric in
private theorem away {δ : ℝ} (hδ : 0 < δ) (hC : thickening δ C ⊆ Ωᶜ)
    (b : ContDiffBump (0 : Plane)) (hb : b.rOut ≤ δ/2) (v : Field) :
    Disjoint (tsupport (mollify b (Ω.indicator v))) C := by
  refine Set.disjoint_left.mpr fun x hx hxC => ?_
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [ball_mem_nhds x (half_pos hδ)] with y hy
  have hz (z : Plane) (hz : z ∈ ball x δ) : Ω.indicator v z = 0 :=
    indicator_of_notMem (hC (ball_subset_thickening hxC δ hz)) _
  have hy₀ := hz y (ball_subset_ball (half_lt_self hδ).le hy)
  refine (ContDiffBump.normed_convolution_eq_right (φ := b) (μ := volume)
    (g := Ω.indicator v) (x₀ := y) ?_).trans hy₀
  intro z hzy
  rw [hy₀]
  apply hz
  exact mem_ball.mpr ((dist_triangle z y x).trans_lt
    ((add_lt_add ((mem_ball.mp hzy).trans_le hb) (mem_ball.mp hy)).trans_eq (add_halves δ)))

/-- Smooth divergence-free approximation in the graph norm of the zero
extension. Each approximant vanishes on a neighborhood of the fixed compact
set in the interior of the complement. -/
theorem approx {Ω C : Set Plane} (ho : IsOpen Ω) (hk : IsCompact C)
    (hC : C ⊆ interior Ωᶜ) {v : Field} {D : Force}
    (hz : ZeroTrace Ω v D) (hs : Solenoidal Ω v) :
    ∃ u : ℕ → Field, (∀ n, ContDiff ℝ ∞ (u n) ∧ (∀ y, divV (u n) y = 0) ∧
      Disjoint (tsupport (u n)) C ∧ MemLp (u n) 2 volume ∧ MemLp (grad (u n)) 2 volume) ∧
      Tendsto (fun n => eLpNorm (u n - Ω.indicator v) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (grad (u n) - Ω.indicator D) 2 volume) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_thickening_subset_open isOpen_interior hC
  let r (n : ℕ) := min (δ/2) (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let B : ℕ → ContDiffBump (0 : Plane) :=
    fun n => ⟨r n/2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hB : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr n).le) (fun _ => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hG := Poincare.zeroTrace_indicator ho.measurableSet hz
  have hS := FarSource.solenoidal_extend ho.measurableSet hs
  have hv : MemLp (Ω.indicator v) 2 volume := by simpa [dx] using hG.1
  have hi := hv.locallyIntegrable one_le_two
  exact ⟨fun n => mollify (B n) (Ω.indicator v), fun n =>
    ⟨mollify_smooth (B n) hi, divergence (B n) hi hS,
      away hδ (hsub.trans interior_subset) (B n) (min_le_left _ _) v,
      mollify_mem (B n) one_le_two (by finiteness) hv, gradient_mem (B n) hG⟩,
    mollify_limit hB one_le_two (by finiteness) hv, gradient_limit hB hG⟩

theorem approx_two {Ω C : Set Plane} (ho : IsOpen Ω) (hk : IsCompact C)
    (hC : C ⊆ interior Ωᶜ) {v : Field}
    (hz : MemLp v 2 (dx Ω)) (hs : Solenoidal Ω v) :
    ∃ u : ℕ → Field, (∀ n, ContDiff ℝ ∞ (u n) ∧ (∀ y, divV (u n) y = 0) ∧
      Disjoint (tsupport (u n)) C ∧ MemLp (u n) 2 volume) ∧
      Tendsto (fun n => eLpNorm (u n - Ω.indicator v) 2 volume) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_thickening_subset_open isOpen_interior hC
  let r (n : ℕ) := min (δ/2) (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let B : ℕ → ContDiffBump (0 : Plane) :=
    fun n => ⟨r n/2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hB : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr n).le) (fun _ => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hS := FarSource.solenoidal_extend ho.measurableSet hs
  have hv : MemLp (Ω.indicator v) 2 volume := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hz
  have hi := hv.locallyIntegrable one_le_two
  exact ⟨fun n => mollify (B n) (Ω.indicator v), fun n =>
    ⟨mollify_smooth (B n) hi, divergence (B n) hi hS,
      away hδ (hsub.trans interior_subset) (B n) (min_le_left _ _) v,
      mollify_mem (B n) one_le_two (by finiteness) hv⟩,
    mollify_limit hB one_le_two (by finiteness) hv⟩

end Finn.GraphMollify
