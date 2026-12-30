-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CapacityPotential
public import Finn.ShiftDrift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.Capacity

/-! From the ordinary Gaussian to normalized free streams for measurable drift. -/

def heat (g : Field) : Flow := fun s y =>
  if s = 0 then g y else ∫ z : Plane, Adjoint.heatDensity s (y - z) • g z

/-- Smoothness, divergence preservation and classical uniform bounds for the
unshifted Gaussian with smooth compact data. -/
structure HeatEstimates (g : Field) : Prop where
  smooth : ∀ s ≥ 0, ContDiff ℝ ∞ (heat g s)
  div : ∀ s ≥ 0, ∀ y, divV (heat g s) y = 0
  joint : ContDiffOn ℝ 1 (Function.uncurry (heat g)) (Ioi (0 : ℝ) ×ˢ univ)
  bounded : ∃ M : ℝ, 0 ≤ M ∧
    (∀ s ≥ 0, ∀ y, ‖heat g s y‖ ≤ M) ∧
    (∀ s ≥ 0, ∀ y, ‖fderiv ℝ (heat g s) y‖ ≤ M) ∧
    (∀ s ≥ 0, ∀ t ≥ 0, ∀ y, ‖heat g s y - heat g t y‖ ≤ M * dist s t)

def GaussianFacts : Prop := ∀ g : Field, SmoothTest {0}ᶜ g →
    (∀ y, divV g y = 0) → HeatEstimates g

def drift (h : Speed) (t s : ℝ) : ℝ := ∫ r in t-s..t, h r

def translated (h : Speed) (t : ℝ) (g : Field) : Flow :=
  fun s => freeAdjoint h t s g

variable {h : Speed} {t s r k : ℝ} {g : Field}

theorem drift_lipschitz (hh : MeasurableSpeed h) (t : ℝ) :
    LipschitzWith 1 (drift h t) := by
  have hi := ShiftDrift.intervalIntegrable hh.1 hh.2
  apply LipschitzWith.of_dist_le_mul
  intro s r
  rw [dist_eq_norm, NNReal.coe_one, one_mul, drift, drift,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (t-s) (t-r)) (hi (t-r) t),
    add_sub_cancel_right]
  have hb (x : ℝ) : ‖h x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hh.2 x).1]
    exact (hh.2 x).2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hb x)).trans_eq ?_
  rw [one_mul, Real.dist_eq, show t - r - (t - s) = s - r by ring]

theorem translated_eq (h : Speed) (t s : ℝ) (g : Field) :
    translated h t g s = heat g s ∘ (fun y => y + (drift h t s, 0)) := by
  funext y
  by_cases hs : s = 0
  · simp [translated, freeAdjoint, hs, heat, drift, show ((0, 0) : Plane) = 0 from rfl]
  · simp only [translated, freeAdjoint, heat, Adjoint.heatDensity, drift, ite_eq_right hs,
      Function.comp_apply]

theorem HeatEstimates.smooth_translated (hg : HeatEstimates g) (h : Speed) (t : ℝ)
    (hs : 0 ≤ s) : ContDiff ℝ ∞ (translated h t g s) := by
  rw [translated_eq]
  exact (hg.smooth s hs).comp (contDiff_id.add contDiff_const)

theorem HeatEstimates.deriv_translated (hg : HeatEstimates g) (h : Speed) (t : ℝ)
    (hs : 0 ≤ s) (y : Plane) :
    fderiv ℝ (translated h t g s) y = fderiv ℝ (heat g s) (y + (drift h t s, 0)) := by
  have hd : DifferentiableAt ℝ (fun z : Plane => z + (drift h t s, 0)) y := by fun_prop
  rw [translated_eq, fderiv_comp y ((hg.smooth s hs).differentiable (by simp) _) hd]
  simp

theorem HeatEstimates.div_translated (hg : HeatEstimates g) (h : Speed) (t : ℝ)
    (hs : 0 ≤ s) (y : Plane) : divV (translated h t g s) y = 0 := by
  simp only [divV, Dx, hg.deriv_translated h t hs]
  exact hg.div s hs _

private theorem diff_potential_param (hg : HeatEstimates g) (y : Plane) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      potential (fun z => heat g p.1 (z + (p.2, 0))) y) (Ioi (0 : ℝ) ×ˢ univ) := by
  let F := fun (p : ℝ × ℝ) (r : ℝ) => rotate (heat g p.1 (r • y + (p.2, 0))) y
  have ho : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  refine ContDiffOn.parametric_intervalIntegral (f := F) (a := 0) (b := 1) ho ?_
  let f := fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2 • y + (z.1.2, 0))
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hc := hg.joint.comp hf.contDiffOn
    (show MapsTo f ((Ioi (0 : ℝ) ×ˢ univ) ×ˢ uIcc (0 : ℝ) 1) (Ioi 0 ×ˢ univ) from
      fun _ hx => ⟨hx.1.1, mem_univ _⟩)
  exact (rotate.contDiff.comp_contDiffOn hc).clm_apply contDiffOn_const

theorem HeatEstimates.time (hg : HeatEstimates g) (hh : MeasurableSpeed h) (t k : ℝ) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 k), ∀ y,
      DifferentiableAt ℝ (fun r => translated h t g r y) s ∧
      DifferentiableAt ℝ (fun r => potential (translated h t g r) y) s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (drift_lipschitz hh t).ae_differentiableAt_real] with s hs hd
  intro y
  simp_rw [translated_eq]
  have hpos {E : Type} [TopologicalSpace E] (z : E) :
      Ioi (0 : ℝ) ×ˢ (univ : Set E) ∈ 𝓝 (s, z) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs.1, mem_univ _⟩
  constructor
  · have hmap : DifferentiableAt ℝ (fun r => (r, y + (drift h t r, 0))) s :=
      differentiableAt_id.prodMk ((differentiableAt_const y).add
        (hd.prodMk (differentiableAt_const (0 : ℝ))))
    exact ((hg.joint.contDiffAt (hpos _)).differentiableAt one_ne_zero).comp s hmap
  · have hmap : DifferentiableAt ℝ (fun r => (r, drift h t r)) s :=
      differentiableAt_id.prodMk hd
    have hc := ((diff_potential_param hg y).contDiffAt
      (hpos (drift h t s))).differentiableAt one_ne_zero
    exact hc.comp s (f := fun r => (r, drift h t r)) hmap

private theorem shift_dist (hh : MeasurableSpeed h) (t s r : ℝ) (y : Plane) :
    dist (y + (drift h t s, 0)) (y + (drift h t r, 0)) ≤ dist s r := by
  rw [dist_add_left, Prod.dist_eq, dist_self]
  exact max_le (by simpa using (drift_lipschitz hh t).dist_le_mul s r) dist_nonneg

private theorem translated_lip (hg : HeatEstimates g) (hh : MeasurableSpeed h) {M : ℝ}
    (hM : 0 ≤ M) (hd : ∀ s ≥ 0, ∀ y, ‖fderiv ℝ (heat g s) y‖ ≤ M)
    (hl : ∀ s ≥ 0, ∀ r ≥ 0, ∀ y, ‖heat g s y - heat g r y‖ ≤ M * dist s r)
    (t : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (y : Plane) :
    ‖translated h t g s y - translated h t g r y‖ ≤ 2 * M * dist s r := by
  have hsp : LipschitzWith ⟨M, hM⟩ (heat g s) :=
    lipschitzWith_of_nnNorm_fderiv_le ((hg.smooth s hs).differentiable (by simp))
      (fun z => hd s hs z)
  let x : Plane := y + (drift h t s, 0)
  let z : Plane := y + (drift h t r, 0)
  have h1 : dist (heat g s x) (heat g s z) ≤ M * dist s r :=
    (hsp.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left (shift_dist hh t s r y) hM)
  rw [translated_eq, translated_eq, ← dist_eq_norm]
  have h2 : dist (heat g s z) (heat g r z) ≤ M * dist s r := by
    rw [dist_eq_norm]
    exact hl s hs r hr z
  exact (dist_triangle _ (heat g s z) _).trans ((add_le_add h1 h2).trans_eq (by ring))

private theorem axis_norm (i : Fin 2) : ‖axis i‖ = 1 := by
  fin_cases i <;> simp [axis, Prod.norm_def]

/-- Uniformity over all translated free trajectories on a window. -/
theorem freeStreams_of_gaussian (hf : GaussianFacts) : FreeStreams := by
  intro g hg hd k _
  have he := hf g hg hd
  obtain ⟨M, hM, hu, hgrad, hl⟩ := he.bounded
  let C := 2 * M + ‖rotate‖ * (2 * M)
  have h1 : 2 * M ≤ C := le_add_of_nonneg_right (by positivity)
  have h2 : ‖rotate‖ * (2 * M) ≤ C := le_add_of_nonneg_left (by positivity)
  have h3 : M ≤ C := (by linarith : M ≤ 2 * M).trans h1
  have h4 : ‖rotate‖ * M ≤ C :=
    (mul_le_mul_of_nonneg_left (by linarith : M ≤ 2 * M) (norm_nonneg rotate)).trans h2
  refine ⟨C, hM.trans h3, ?_⟩
  intro h hh t
  have hval (s : ℝ) (hs : 0 ≤ s) (y : Plane) : ‖translated h t g s y‖ ≤ M := by
    rw [translated_eq]
    exact hu s hs _
  have hsmooth {s : ℝ} (hs : 0 ≤ s) := he.smooth_translated h t hs
  have hdiv {s : ℝ} (hs : 0 ≤ s) := he.div_translated h t hs
  refine ⟨fun s => potential (translated h t g s), ?_⟩
  change Regular _ (translated h t g) k C
  refine ⟨fun _ hs => potential_smooth (hsmooth hs.1) (hdiv hs.1),
    fun _ _ => potential_zero _, fun _ hs => potential_velocity (hsmooth hs.1) (hdiv hs.1),
    fun s hs y _ => (hval s hs.1 y).trans h3, ?_, ?_, ?_, ?_⟩
  · intro s hs i y _
    rw [Dx, he.deriv_translated h t hs.1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [axis_norm, mul_one]
    exact (hgrad s hs.1 _).trans h3
  · intro s hs y hy
    exact (potential_le (fun z _ => hval s hs.1 z) hy).trans
      (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _))
  · intro s hs r hr y hy
    have hb := translated_lip he hh hM hgrad hl t hs.1 hr.1
    refine ⟨(hb y).trans (mul_le_mul_of_nonneg_right h1 dist_nonneg), ?_⟩
    refine (potential_sub_le (hsmooth hs.1).continuous (hsmooth hr.1).continuous
      (fun z _ => hb z) hy).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 dist_nonneg) (Real.sqrt_nonneg _)
  · filter_upwards [he.time hh t k] with s hs
    exact fun y _ => hs y

end Finn.Capacity
