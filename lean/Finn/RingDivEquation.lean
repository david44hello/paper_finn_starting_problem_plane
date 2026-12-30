-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RingDiv

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Finn.RingDiv

open Vorticity

/-! A primitive of an integrable mean-zero function vanishes at both
endpoints. We apply this first to the angular remainder on almost every
radius, and then to the angular mean along the radial interval. -/

private theorem primitive_parts {a b : ℝ} (hab : a ≤ b) {f g d : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b)) (hz : (∫ x in Ioo a b, f x) = 0)
    (hg : ContDiff ℝ 1 g) (hd : ∀ x, HasDerivAt g (d x) x) :
    (∫ x in Ioo a b, f x * g x + (∫ s in Ioo a x, f s) * d x) = 0 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hf
  have ha := hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hb := ha.integral_deriv_mul_eq_sub hg.contDiffOn.absolutelyContinuousOnInterval
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, hz,
    intervalIntegral.integral_same, zero_mul, zero_mul, sub_zero] at hb
  refine Eq.trans (integral_congr_ae ?_) hb
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hi.ae_hasDerivAt_integral] with x hx hdx
  have hx' : x ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact Ioo_subset_Icc_self hx
  rw [(hdx hx' a (by simp)).deriv, (hd x).deriv,
    intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]

/-- Integrate over the triangular region s < t with an extra parameter.
Using the product measure keeps joint measurability for an L¹ input. -/
private theorem primitive_integrable {ν : Measure ℝ} [SFinite ν] {a b : ℝ} {H : Scalar}
    (hH : Integrable H (ν.prod (volume.restrict (Ioo a b)))) :
    Integrable (fun p : Plane => ∫ s in Ioo a p.2, H (p.1, s))
      (ν.prod (volume.restrict (Ioo a b))) := by
  let ρ : Measure ℝ := volume.restrict (Ioo a b)
  have hi : Integrable (fun z : Plane × ℝ => H (z.1.2, z.2)) ((ρ.prod ν).prod ρ) :=
    (measurePreserving_prodAssoc ρ ν ρ).integrable_comp_of_integrable (hH.comp_snd ρ)
  have hm : MeasurableSet {z : Plane × ℝ | z.2 < z.1.1} :=
    measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)
  refine (hi.indicator hm).integral_prod_left.swap.congr ?_
  have hmem : ∀ᵐ p ∂ν.prod ρ, p.2 ∈ Ioo a b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hmem] with p hp
  change (∫ s, (Iio p.2).indicator (fun s => H (p.1, s)) s ∂ρ) = _
  unfold ρ
  rw [integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioo, min_eq_left hp.2.le]

private theorem mul_continuous {H g : Scalar} (hH : Integrable H μ) (hg : Continuous g) :
    Integrable (fun p => H p * g p) μ := by
  unfold μ at hH ⊢
  rw [Measure.prod_restrict] at hH ⊢
  exact IntegrableOn.mul_continuousOn_of_subset hH hg.continuousOn
    (measurableSet_Ioo.prod measurableSet_Ioo) (isCompact_Icc.prod isCompact_Icc)
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private theorem continuous_Dx {g : Scalar} (hg : ContDiff ℝ 1 g) (i : Fin 2) :
    Continuous (Dx i g) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

@[local instance] private theorem angles_finite : IsFiniteMeasure (volume.restrict angles) := by
  unfold angles
  infer_instance

private theorem angular_parts {F g : Scalar} (hF : Integrable F μ)
    (havg : IntegrableOn (avg F) radii) (hg : ContDiff ℝ 1 g) :
    Integrable (fun p => (F p - avg F p.1) * g p + angular F p * Dx 1 g p) μ ∧
    (∫ p, (F p - avg F p.1) * g p + angular F p * Dx 1 g p ∂μ) = 0 := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hrem : Integrable (fun p => F p - avg F p.1) μ :=
    hF.sub (havg.comp_fst (volume.restrict angles))
  have ha : Integrable (angular F) μ := primitive_integrable hrem
  have hi := (mul_continuous hrem hg.continuous).add (mul_continuous ha (continuous_Dx hg 1))
  refine ⟨hi, (integral_prod _ hi).trans ?_⟩
  apply integral_eq_zero_of_ae
  filter_upwards [hF.prod_right_ae, hrem.prod_right_ae] with r hr hremr
  refine primitive_parts hπ hremr ?_ (hg.comp (contDiff_const.prodMk contDiff_id)) ?_
  · change (∫ t in angles, F (r,t) - avg F r) = 0
    rw [integral_sub hr (integrable_const _), setIntegral_const, smul_eq_mul]
    have hlen : volume.real angles = 2 * Real.pi := by
      rw [angles, Real.volume_real_Ioo_of_le hπ]
      ring
    rw [hlen, avg, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, sub_self]
  · intro t
    exact (hg.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))

private theorem radial_parts {F g : Scalar} (hF : Integrable F μ) (hz : (∫ p, F p ∂μ) = 0)
    (havg : IntegrableOn (avg F) radii) (hg : ContDiff ℝ 1 g) :
    Integrable (fun p => avg F p.1 * g p + radial F p.1 * Dx 0 g p) μ ∧
    (∫ p, avg F p.1 * g p + radial F p.1 * Dx 0 g p ∂μ) = 0 := by
  have hmean : Integrable (fun p => avg F p.1) μ := havg.comp_fst _
  have hr : Integrable (fun p => radial F p.1) μ := (primitive_integrable hmean.swap).swap
  have hi := (mul_continuous hmean hg.continuous).add (mul_continuous hr (continuous_Dx hg 0))
  refine ⟨hi, (integral_prod_symm _ hi).trans ?_⟩
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  refine primitive_parts (by norm_num : (1 : ℝ) ≤ 3/2) havg ?_
    (hg.comp (contDiff_id.prodMk contDiff_const)) ?_
  · change (∫ r in radii, avg F r) = 0
    unfold avg
    rw [integral_const_mul, ← integral_prod _ hF, hz, mul_zero]
  · intro r
    exact (hg.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r t))

/-- The two primitive terms give the weak divergence identity for every
integrable load of total mass zero on the rectangle. -/
theorem rectangleFormula : RectangleFormula := by
  intro F hF hz g hg
  have havg : IntegrableOn (avg F) radii := hF.integral_prod_left.const_mul _
  obtain ⟨hr, hr0⟩ := radial_parts hF hz havg hg
  obtain ⟨ha, ha0⟩ := angular_parts hF havg hg
  have he : (fun p => F p * g p + (radial F p.1 * Dx 0 g p + angular F p * Dx 1 g p)) =
      (fun p => (avg F p.1 * g p + radial F p.1 * Dx 0 g p) +
        ((F p - avg F p.1) * g p + angular F p * Dx 1 g p)) := by
    funext p
    ring
  rw [he]
  exact ⟨hr.add ha, by rw [integral_add hr ha, hr0, ha0, add_zero]⟩

end Finn.RingDiv
