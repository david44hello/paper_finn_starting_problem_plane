-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RingDiv

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RingDiv

open Vorticity

/-! The primitive in either variable has operator norm at most the length
of that interval. Hölder gives the estimate on a slice and Tonelli sums
the q-th powers over the other variable. -/

variable {q : ℝ≥0∞}

private theorem slice_bound {ν : Measure ℝ} {f g : ℝ → ℝ}
    (hq : 1 ≤ q) (ht : q ≠ ⊤)
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (h : ∀ᵐ y ∂ν, ‖g y‖ₑ ≤ ∫⁻ t, ‖f t‖ₑ ∂ν) :
    eLpNorm g q ν ≤ ν univ * eLpNorm f q ν := by
  have h0 := (zero_lt_one.trans_le hq).ne'
  have hr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono ht hq
  have hi : 1 / q.toReal ≤ 1 := div_le_self zero_le_one hr
  calc
    _ ≤ eLpNorm (fun _ : ℝ => ∫⁻ t, ‖f t‖ₑ ∂ν) q ν :=
      eLpNorm_mono_eNorm_ae hg (by simpa using h)
    _ = (∫⁻ t, ‖f t‖ₑ ∂ν) * ν univ ^ (1 / q.toReal) := by
      rw [eLpNorm_const' _ h0 ht, eNorm_eq_self]
    _ ≤ (eLpNorm f q ν * ν univ ^ (1 - 1 / q.toReal)) * ν univ ^ (1 / q.toReal) := by
      apply mul_le_mul_left
      simpa only [ENNReal.toReal_one, div_one, eLpNorm_one_eq_lintegral_eNorm hf] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hf
    _ = _ := by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hi) (by positivity),
        sub_add_cancel, ENNReal.rpow_one, mul_comm]

private theorem rectangle_bound {ρ ν : Measure ℝ} [IsFiniteMeasure ν] {F G : Scalar}
    (hq : 1 ≤ q) (ht : q ≠ ⊤)
    (hF : AEStronglyMeasurable F (ρ.prod ν)) (hG : AEStronglyMeasurable G (ρ.prod ν))
    (h : ∀ᵐ p ∂ρ.prod ν, ‖G p‖ₑ ≤ ∫⁻ t, ‖F (p.1,t)‖ₑ ∂ν) :
    eLpNorm G q (ρ.prod ν) ≤ ν univ * eLpNorm F q (ρ.prod ν) := by
  have h0 := (zero_lt_one.trans_le hq).ne'
  have hr := ENNReal.toReal_pos h0 ht
  rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    eLpNorm_eq_eLpNorm' h0 ht hG, eLpNorm_eq_eLpNorm' h0 ht hF,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr,
    lintegral_prod _ (hG.eNorm.pow_const q.toReal),
    lintegral_prod _ (hF.eNorm.pow_const q.toReal),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le (measure_ne_top _ _))]
  refine lintegral_mono_ae ?_
  filter_upwards [hF.prodMk_left, hG.prodMk_left, Measure.ae_ae_of_ae_prod h] with x hf hg hx
  have he := ENNReal.rpow_le_rpow (slice_bound hq ht hf hg hx) hr.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, eLpNorm_eq_eLpNorm' h0 ht hg,
    eLpNorm_eq_eLpNorm' h0 ht hf, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr] at he
  exact he

/-! Write the variable endpoint as an indicator on a product space.
The identification with the original integral is needed only inside the
interval, so no measurability outside the rectangle is required. -/

private theorem primitive_bound {ρ : Measure ℝ} {a b : ℝ} {F : Scalar}
    (hq : 1 ≤ q) (ht : q ≠ ⊤)
    (hF : AEStronglyMeasurable F (ρ.prod (volume.restrict (Ioo a b)))) :
    let ν := volume.restrict (Ioo a b)
    let G : Scalar := fun p => ∫ t in Ioo a p.2, F (p.1,t)
    AEStronglyMeasurable G (ρ.prod ν) ∧
      eLpNorm G q (ρ.prod ν) ≤ ν univ * eLpNorm F q (ρ.prod ν) := by
  intro ν G
  let S := {z : Plane × ℝ | z.2 ∈ Ioo a z.1.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
  have hm : AEStronglyMeasurable (fun z : Plane × ℝ => F (z.1.1,z.2))
      ((ρ.prod ν).prod ν) :=
    hF.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id ν))
  have hp : ∀ᵐ p ∂ρ.prod ν, Ioo a p.2 ⊆ Ioo a b := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (s := Ioo a b) measurableSet_Ioo)] with p h
    exact Ioo_subset_Ioo_right h.2.le
  have hG : AEStronglyMeasurable G (ρ.prod ν) := by
    refine (hm.indicator hS).integral_prod_right'.congr ?_
    filter_upwards [hp] with p h
    change (∫ t, (Ioo a p.2).indicator (fun t => F (p.1,t)) t ∂ν) =
      ∫ t in Ioo a p.2, F (p.1,t)
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset h]
  refine ⟨hG, rectangle_bound hq ht hF hG ?_⟩
  filter_upwards [hp] with p h
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set h)

variable {F : Scalar}

private theorem avg_bound (hq : 1 ≤ q) (ht : q ≠ ⊤) (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun p : Plane => avg F p.1) μ ∧
      eLpNorm (fun p : Plane => avg F p.1) q μ ≤ eLpNorm F q μ := by
  let : IsFiniteMeasure (volume.restrict angles) := by unfold angles; infer_instance
  let B : Scalar := fun p => ∫ t in angles, F (p.1,t)
  have hB : AEStronglyMeasurable B μ := hF.integral_prod_right'.comp_fst
  have hb := rectangle_bound hq ht hF hB
    (ae_of_all _ fun _ => eNorm_integral_le_lintegral_eNorm _)
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨hB.const_smul (2 * Real.pi)⁻¹, ?_⟩
  change eLpNorm ((2 * Real.pi)⁻¹ • B) q μ ≤ _
  rw [eLpNorm_const_smul]
  refine (mul_le_mul_right hb _).trans ?_
  rw [← mul_assoc, Measure.restrict_apply_univ, angles, Real.volume_Ioo,
    sub_neg_eq_add, ← two_mul, Real.eNorm_of_nonneg (inv_nonneg.mpr hπ.le),
    ENNReal.ofReal_inv_of_pos hπ,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hπ).ne' ENNReal.ofReal_ne_top, one_mul]
  exact le_rfl

private theorem radial_bound (hq : 1 ≤ q) (ht : q ≠ ⊤)
    (hA : AEStronglyMeasurable (fun p : Plane => avg F p.1) μ)
    (ha : eLpNorm (fun p : Plane => avg F p.1) q μ ≤ eLpNorm F q μ) :
    AEStronglyMeasurable (fun p : Plane => radial F p.1) μ ∧
      eLpNorm (fun p : Plane => radial F p.1) q μ ≤ volume radii * eLpNorm F q μ := by
  let : IsFiniteMeasure (volume.restrict angles) := by unfold angles; infer_instance
  let : IsFiniteMeasure (volume.restrict radii) := by unfold radii; infer_instance
  obtain ⟨hG, hg⟩ := primitive_bound (a := 1) (b := 3/2) hq ht hA.prod_swap
  have hR : AEStronglyMeasurable (fun p : Plane => radial F p.1) μ := hG.prod_swap
  refine ⟨hR, ?_⟩
  have hs : MeasurePreserving Prod.swap
      ((volume.restrict angles).prod (volume.restrict radii)) μ :=
    Measure.measurePreserving_swap
  rw [← eLpNorm_comp_measurePreserving hR hs]
  rw [← eLpNorm_comp_measurePreserving hA hs] at ha
  rw [Measure.restrict_apply_univ] at hg
  exact hg.trans (mul_le_mul_right ha _)

private theorem angular_bound (hq : 1 ≤ q) (ht : q ≠ ⊤)
    (hF : AEStronglyMeasurable F μ)
    (hA : AEStronglyMeasurable (fun p : Plane => avg F p.1) μ)
    (ha : eLpNorm (fun p : Plane => avg F p.1) q μ ≤ eLpNorm F q μ) :
    AEStronglyMeasurable (angular F) μ ∧
      eLpNorm (angular F) q μ ≤ 2 * volume angles * eLpNorm F q μ := by
  obtain ⟨hG, hg⟩ := primitive_bound (a := -Real.pi) (b := Real.pi) hq ht (hF.sub hA)
  rw [Measure.restrict_apply_univ] at hg
  refine ⟨hG, hg.trans ?_⟩
  rw [mul_comm 2, mul_assoc, two_mul]
  exact mul_le_mul_right ((eLpNorm_sub_le hq).trans (add_le_add le_rfl ha)) _

private theorem continuous_pair {u v : Plane → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => (!₂[u p, v p] : Vec)) := by
  have h : Continuous (fun p => ![u p, v p]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [hu, hv]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

private theorem norm_pair {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ‖(!₂[u, v] : Vec)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simpa using h

private theorem constant_finite : volume radii + 2 * volume angles < ⊤ := by
  rw [radii, angles, Real.volume_Ioo, Real.volume_Ioo]
  finiteness

/-- The norm bound is the radial length plus twice the angular length.
The factor two comes from subtracting the angular mean. -/
theorem vector_bound (hq : 1 ≤ q) (ht : q ≠ ⊤) (hF : MemLp F q μ) :
    MemLp (vector F) q μ ∧
      eLpNorm (vector F) q μ ≤ (volume radii + 2 * volume angles) * eLpNorm F q μ := by
  obtain ⟨hA, ha⟩ := avg_bound hq ht hF.aestronglyMeasurable
  obtain ⟨hR, hr⟩ := radial_bound hq ht hA ha
  obtain ⟨hT, ht'⟩ := angular_bound hq ht hF.aestronglyMeasurable hA ha
  let R : Field := fun p => (radial F p.1 / p.1) • !₂[Real.cos p.2, Real.sin p.2]
  let T : Field := fun p => angular F p • !₂[-Real.sin p.2, Real.cos p.2]
  have hc : Continuous (fun p : Plane => Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  have hs : Continuous (fun p : Plane => Real.sin p.2) := Real.continuous_sin.comp continuous_snd
  have hRm : AEStronglyMeasurable R μ :=
    (hR.aemeasurable.div measurable_fst.aemeasurable).aestronglyMeasurable.smul
      (continuous_pair hc hs).aestronglyMeasurable
  have hTm : AEStronglyMeasurable T μ :=
    hT.smul (continuous_pair hs.neg hc).aestronglyMeasurable
  have hRn : eLpNorm R q μ ≤ eLpNorm (fun p : Plane => radial F p.1) q μ := by
    refine eLpNorm_mono_ae hRm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (s := radii) measurableSet_Ioo)] with p hp
    have h1 : 1 ≤ p.1 := hp.1.le
    dsimp only [R]
    rw [norm_smul, norm_pair (Real.cos_sq_add_sin_sq _), mul_one, norm_div,
      Real.norm_eq_abs p.1, abs_of_nonneg (zero_le_one.trans h1)]
    exact div_le_self (norm_nonneg _) h1
  have hTn : eLpNorm T q μ ≤ eLpNorm (angular F) q μ := by
    refine eLpNorm_mono hTm fun p => ?_
    dsimp only [T]
    rw [norm_smul, norm_pair (u := -Real.sin p.2) (v := Real.cos p.2)
      (by rw [neg_sq, Real.sin_sq_add_cos_sq]), mul_one]
  have hb : eLpNorm (vector F) q μ ≤
      (volume radii + 2 * volume angles) * eLpNorm F q μ := by
    rw [add_mul]
    exact (eLpNorm_add_le (f := R) (g := T) hq).trans
      (add_le_add (hRn.trans hr) (hTn.trans ht'))
  exact ⟨(memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq)).2
    (hb.trans_lt (ENNReal.mul_lt_top constant_finite hF.eLpNorm_lt_top)), hb⟩

/-- The rectangle estimate for all finite exponents starting at one. -/
theorem rectangleEstimate (hq : 1 ≤ q) (ht : q < ⊤) : RectangleEstimate q :=
  ⟨_, constant_finite, fun _ hF => vector_bound hq ht.ne hF⟩

end Finn.RingDiv
