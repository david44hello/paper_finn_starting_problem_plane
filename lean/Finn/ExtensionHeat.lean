-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AdjointFree

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

open Adjoint

/-! ## Lemma 9. The backward heat extension

The initial field is the whole-plane V(0). We use the Gaussian normalized
in `AdjointFree`. The matrix norm in the energy identity is the Euclidean
norm of all four entries, whereas `Tensor` carries the maximum column norm.
-/

/-- Heat flow at positive lag, with no drift. -/
def heat (u : Field) (τ : ℝ) (x : Plane) : Vec :=
  ∫ z, heatDensity τ (x - z) • u z

/-- V₂ at negative time. The drift is one on the entire negative half-line. -/
def backward (u : Field) (t : ℝ) (y : Plane) : Vec :=
  heat u |t| (y - (t, 0))

/-- The negative-time stress whose divergence is −2 ΔV₂. -/
def past (u : Field) (t : ℝ) (y : Plane) : Tensor :=
  (-2 : ℝ) • grad (backward u t) y

variable {u : Field} {τ t : ℝ}

theorem heatDensity_memLp (hτ : 0 < τ) : MemLp (heatDensity τ) 2 volume := by
  have hi : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity hτ]; exact one_ne_zero)
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  simp_rw [sq]
  refine hi.mul_bdd hi.aestronglyMeasurable (c := 1 / (4 * Real.pi * τ))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (heatDensity_nonneg hτ x)]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    (by positivity)

/-- The Bochner integral defining the heat extension exists at every
positive lag and every spatial point even for merely L² data. -/
theorem integrable_heat (hu : MemLp u 2 volume) (hτ : 0 < τ) (x : Plane) :
    Integrable (fun z => heatDensity τ (x - z) • u z) := by
  have h : MemLp (fun z => heatDensity τ (x - z)) 2 volume :=
    (heatDensity_memLp hτ).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  exact memLp_one_iff_integrable.mp (h.smul hu)

/-- A wider Gaussian dominates all nearby kernels. -/
theorem density_bound {s : ℝ} {x y : Plane} (hτ : 0 < τ)
    (hl : τ / 2 < s) (hr : s < 2 * τ) (hd : radius (x - y) ^ 2 < τ) (z : Plane) :
    heatDensity s (y - z) ≤ 8 * Real.exp 1 * heatDensity (4 * τ) (x - z) := by
  have hs : 0 < s := by linarith
  have hdist : radius (x - z) ^ 2 ≤ 2 * (τ + radius (y - z) ^ 2) := by
    have hr2 (a : Plane) : radius a ^ 2 = a.1 ^ 2 + a.2 ^ 2 := Real.sq_sqrt (by positivity)
    simp only [hr2, Prod.fst_sub, Prod.snd_sub] at hd ⊢
    nlinarith [sq_nonneg (x.1 - 2*y.1 + z.1), sq_nonneg (x.2 - 2*y.2 + z.2)]
  have hexp : -(radius (y - z) ^ 2) / (4*s) ≤ 1 + -(radius (x - z) ^ 2) / (4*(4*τ)) := by
    calc
      _ ≤ -(radius (y - z) ^ 2) / (4*(2*τ)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ ≤ _ := by field_simp; linarith
  unfold heatDensity
  refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity)).trans ?_
  rw [Real.exp_add, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left (show τ ≤ 2*s by linarith)
    (show 0 ≤ 16 * Real.pi * Real.exp 1 * Real.exp (-(radius (x-z)^2) / (4*(4*τ))) by positivity)
  linarith only [h]

theorem continuousAt_heat (hu : MemLp u 2 volume) (hτ : 0 < τ) (x : Plane) :
    ContinuousAt (Function.uncurry (heat u)) (τ, x) := by
  let F := fun (p : ℝ × Plane) (z : Plane) => heatDensity p.1 (p.2 - z) • u z
  have hi := (integrable_heat hu (show 0 < 4*τ by positivity) x).norm.const_mul
    (8 * Real.exp 1)
  have hl : ∀ᶠ p : ℝ × Plane in 𝓝 (τ, x), τ / 2 < p.1 :=
    continuousAt_fst.eventually (lt_mem_nhds (by dsimp; linarith))
  refine continuousAt_of_dominated (F := F) ?_ ?_ hi ?_
  · exact hl.mono fun p hp => (integrable_heat hu (by linarith : 0 < p.1)
      p.2).aestronglyMeasurable
  · have hr : ∀ᶠ p : ℝ × Plane in 𝓝 (τ, x), p.1 < 2 * τ :=
      continuousAt_fst.eventually (gt_mem_nhds (by dsimp; linarith))
    have hd : ∀ᶠ p : ℝ × Plane in 𝓝 (τ, x), radius (x - p.2) ^ 2 < τ := by
      have hc : Continuous (fun p : ℝ × Plane => radius (x - p.2) ^ 2) := by
        unfold radius
        fun_prop
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [radius]))
    filter_upwards [hl, hr, hd] with p hp hq hd'
    refine Eventually.of_forall fun z => ?_
    have hs : 0 < p.1 := by linarith
    simp only [F, norm_smul, Real.norm_of_nonneg (heatDensity_nonneg hs _),
      Real.norm_of_nonneg (heatDensity_nonneg (show 0 < 4*τ by positivity) _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (density_bound hτ hp hq hd' z) (norm_nonneg _)
  · refine Eventually.of_forall fun z => ?_
    unfold F heatDensity radius
    have h : 4 * Real.pi * (τ, x).1 ≠ 0 := by dsimp; positivity
    have h' : 4 * (τ, x).1 ≠ 0 := by dsimp; positivity
    fun_prop (disch := assumption)

/-- Joint measurability of the actual spatial derivative on negative times. -/
theorem past_measurable (hu : MemLp u 2 volume) :
    AEStronglyMeasurable (Function.uncurry (past u))
      (volume.restrict (Iio (0 : ℝ) ×ˢ (univ : Set Plane))) := by
  let B := fun (t : Iio (0 : ℝ)) => backward u t
  have hc : Continuous (Function.uncurry B) := by
    let s := fun p : Iio (0 : ℝ) × Plane => (|(p.1 : ℝ)|, p.2 - (p.1.val, (0 : ℝ)))
    have hs : Continuous s := by unfold s; fun_prop
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : (p.1 : ℝ) < 0 := p.1.property
    have hx : ContinuousAt (Function.uncurry (heat u)) (s p) :=
      continuousAt_heat hu (abs_pos.mpr hp.ne) (s p).2
    exact hx.comp (hs.continuousAt (x := p))
  apply AEMeasurable.aestronglyMeasurable
  apply aemeasurable_restrict_of_measurable_subtype (measurableSet_Iio.prod MeasurableSet.univ)
  let S := Iio (0 : ℝ) ×ˢ (univ : Set Plane)
  let r := fun p : S => ((⟨p.val.1, p.property.1⟩ : Iio (0 : ℝ)), p.val.2)
  have hr : Measurable r := by unfold r; fun_prop
  have hm : Measurable (fun p : S => grad (backward u p.val.1) p.val.2) := by
    apply Measurable.of_eval
    intro i
    change Measurable ((fun q : Iio (0 : ℝ) × Plane =>
      fderiv ℝ (B q.1) q.2 (axis i)) ∘ r)
    exact (measurable_fderiv_apply_const_with_param ℝ hc (axis i)).comp hr
  exact (measurable_const (a := (-2 : ℝ))).smul hm

theorem grad_backward (u : Field) (t : ℝ) (y : Plane) :
    grad (backward u t) y = grad (heat u |t|) (y - (t, 0)) := by
  funext i
  change (fderiv ℝ (fun z => heat u |t| (z - (t, 0))) y) (axis i) = _
  rw [fderiv_comp_sub]
  rfl

/-- The scalar coefficient in a squared matrix norm. -/
theorem matrixSize_smul_sq (c : ℝ) (A : Tensor) :
    matrixSize (c • A) ^ 2 = c ^ 2 * matrixSize A ^ 2 := by
  unfold matrixSize
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

theorem norm_le_matrixSize (A : Tensor) : ‖A‖ ≤ matrixSize A := by
  rw [pi_norm_le_iff_of_nonneg (show 0 ≤ matrixSize A from Real.sqrt_nonneg _)]
  intro i
  rw [matrixSize, Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact Finset.single_le_sum (f := fun j => ‖A j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Classical heat dissipation for the unshifted Gaussian on positive lags. -/
def HeatEnergy (u : Field) : Prop :=
  2 * (∫⁻ τ in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (matrixSize (grad (heat u τ) x) ^ 2)) =
    eLpNorm u 2 volume ^ 2

/-- Translation in space and reversal in time take the usual heat
dissipation to the exact negative-time identity of Lemma 9. -/
theorem past_energy (he : HeatEnergy u) :
    (∫⁻ t in Iio (0 : ℝ), ∫⁻ y, ENNReal.ofReal (matrixSize (past u t y) ^ 2)) =
      2 * eLpNorm u 2 volume ^ 2 := by
  let d := fun τ => ∫⁻ x, ENNReal.ofReal (matrixSize (grad (heat u τ) x) ^ 2)
  have hpre : (fun t : ℝ => -t) ⁻¹' Ioi 0 = Iio 0 := by ext t; simp
  have hrev := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    measurableEmbedding_neg d (Ioi 0)
  rw [hpre] at hrev
  change 2 * (∫⁻ τ in Ioi 0, d τ) = _ at he
  rw [← he, ← hrev, ← mul_assoc, ← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_congr_fun measurableSet_Iio fun t ht => ?_
  simp only [past, grad_backward, abs_of_neg (mem_Iio.mp ht), matrixSize_smul_sq,
    ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_right_eq_self
      (fun x => ENNReal.ofReal (matrixSize (grad (heat u (-t)) x) ^ 2)) (t, 0)]
  norm_num [d]

end Finn.Extension
