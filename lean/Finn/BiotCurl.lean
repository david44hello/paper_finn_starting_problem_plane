-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Biot

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Biot
open Vorticity FarSource Finn.Representation

variable {f : Scalar}

/-! ### Testing the correction

First put the full convolution against a compact test. The singular
kernel can be truncated on the support of the pairing, which justifies
Fubini without any smoothness assumption on the source. -/

variable {G : Field} {g : Scalar}

private theorem support_radius {E : Type} [NormedAddCommGroup E] {u : Plane → E}
    (h : HasCompactSupport u) : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ radius x → u x = 0 := by
  have hc : Continuous radius := by unfold radius; fun_prop
  obtain ⟨B,hB⟩ := h.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|+1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport ?_⟩
  intro h
  have hb := hB x h
  rw [Real.norm_eq_abs] at hb
  linarith [le_abs_self B, le_abs_self (radius x)]

private theorem integrable_pair {α : Type} [MeasurableSpace α] {μ : Measure α}
    {u v : α → Vec} (hu : Integrable u μ) (hv : AEStronglyMeasurable v μ)
    {B : ℝ} (hb : ∀ x, ‖v x‖ ≤ B) : Integrable (fun x => inner ℝ (u x) (v x)) μ := by
  refine (hu.norm.mul_const B).mono' (hu.aestronglyMeasurable.inner hv) ?_
  exact ae_of_all _ fun x => (norm_inner_le_norm (𝕜 := ℝ) (u x) (v x)).trans
    (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))

private theorem joint (hs : tsupport f ⊆ annulus) (hf : Integrable f)
    (hG : SmoothTest univ G) :
    Integrable (fun w : Plane × Plane => inner ℝ (f w.2 • rotInv (w.1-w.2)) (G w.1))
      (volume.prod volume) := by
  obtain ⟨R,hR,hout⟩ := support_radius hG.2.1
  obtain ⟨B,hB⟩ := hG.2.1.exists_bound_of_continuous hG.1.continuous
  have hk := hf.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
    (local_integrable (show 0 < R+2 by positivity))
  apply (integrable_pair hk (hG.1.continuous.comp continuous_fst).aestronglyMeasurable
    (B := B) (fun w => hB w.1)).congr
  refine ae_of_all _ fun w => ?_
  change inner ℝ (f w.2 • localKernel (R+2) (w.1-w.2)) (G w.1) =
    inner ℝ (f w.2 • rotInv (w.1-w.2)) (G w.1)
  rcases lt_or_ge (radius w.1) R with h | h
  · rw [congrFun (truncate h hs) w.2]
  simp [hout _ h]

/-- Fubini for a spatial test, with absolute integrability of the outer pairing. -/
theorem test (hs : tsupport f ⊆ annulus) (hf : Integrable f) (hG : SmoothTest univ G) :
    Integrable (fun y => inner ℝ (biot f y) (G y)) ∧
    (∫ y, inner ℝ (biot f y) (G y)) =
      (2 * Real.pi)⁻¹ * ∫ z, f z * ∫ y, inner ℝ (rotInv (y-z)) (G y) := by
  let H := fun w : Plane × Plane => inner ℝ (f w.2 • rotInv (w.1-w.2)) (G w.1)
  have hi : Integrable H (volume.prod volume) := joint hs hf hG
  have he : (fun y => inner ℝ (biot f y) (G y)) =ᵐ[volume]
      (fun y => (2 * Real.pi)⁻¹ * ∫ z, H (y,z)) := by
    filter_upwards [integrable_ae hs hf] with y hy
    rw [biot, real_inner_smul_left, real_inner_comm, ← integral_inner hy]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
  refine ⟨(hi.integral_prod_left.const_mul _).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, ← integral_prod H hi, integral_prod_symm H hi]
  simp only [H, real_inner_smul_left, integral_const_mul]

/-- The kernel against a translated compact test is integrable for each shift. -/
private theorem shifted (hG : SmoothTest univ G) (z : Plane) :
    Integrable (fun x => inner ℝ (rotInv x) (G (x+z))) := by
  obtain ⟨R,hR,hout⟩ := support_radius hG.2.1
  obtain ⟨B,hB⟩ := hG.2.1.exists_bound_of_continuous hG.1.continuous
  have hrad : 0 ≤ radius z := Real.sqrt_nonneg _
  have hc : Continuous (fun x => G (x+z)) := hG.1.continuous.comp (continuous_id.add continuous_const)
  apply (integrable_pair (local_integrable (show 0 < R + radius z by positivity))
    hc.aestronglyMeasurable (B := B) (fun x => hB (x+z))).congr
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ disk (R + radius z)
  · simp only [localKernel, indicator_of_mem hx]
  have he : radius x ≤ radius (x+z) + radius z := by
    simpa [radius] using Annulus.radius_triangle (x+z) (-z)
  change ¬radius x < R + radius z at hx
  simp [hout (x+z) (by linarith)]

private theorem polar_integrable {u : Scalar} (hm : Measurable u) (hi : Integrable u) :
    IntegrableOn (fun t : Plane => t.1 * u (polarCoord.symm t)) polarCoord.target := by
  refine ⟨(measurable_fst.mul (hm.comp continuous_polarCoord_symm.measurable)).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_comp_polarCoord_symm] at h
  refine lt_of_eq_of_lt (setLIntegral_congr_fun polarCoord.open_target.measurableSet
    fun t ht => ?_) h
  rw [eNorm_mul, Real.eNorm_of_nonneg (le_of_lt (show 0 < t.1 from ht.1)), smul_eq_mul]

private def polarPair (G : Field) (z t : Plane) : ℝ :=
  t.1 * inner ℝ (rotInv (polarCoord.symm t)) (G (polarCoord.symm t + z))

private theorem polar_pair (hG : SmoothTest univ G) (z : Plane) :
    Integrable (polarPair G z) ((volume.restrict (Ioi 0)).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) ∧
    (∫ y, inner ℝ (rotInv (y-z)) (G y)) =
      ∫ t, polarPair G z t ∂(volume.restrict (Ioi 0)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
  have hm : Measurable (fun x => inner ℝ (rotInv x) (G (x+z))) :=
    measurable_rotInv.inner (hG.1.continuous.measurable.comp (measurable_id.add measurable_const))
  have hi := polar_integrable hm (shifted hG z)
  have he := integral_comp_polarCoord_symm (fun x => inner ℝ (rotInv x) (G (x+z)))
  rw [IntegrableOn, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at he
  refine ⟨hi, ?_⟩
  rw [← integral_add_right_eq_self (fun y => inner ℝ (rotInv (y-z)) (G y)) z]
  simpa only [add_sub_cancel_right, polarPair, smul_eq_mul, Measure.volume_eq_prod] using he.symm

private theorem expand_derivative (g : Scalar) (x : Plane) (a b : ℝ) :
    fderiv ℝ g x (a,b) = a * Dx 0 g x + b * Dx 1 g x := by
  have he : (a,b) = a • axis 0 + b • axis 1 := by ext <;> simp [axis]
  rw [he, map_add, map_smul, map_smul]
  rfl

private def point (r θ : ℝ) : Plane := (r * Real.cos θ, r * Real.sin θ)

private theorem radius_point {r : ℝ} (hr : 0 < r) (θ : ℝ) : radius (point r θ) = r := by
  simp only [point, radius, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
    Real.sqrt_sq hr.le]

/-- On each ray the curl test is minus the radial derivative. -/
private theorem radial_deriv (hg : SmoothTest univ g) (z : Plane) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) :
    HasDerivAt (fun s => -g (point s θ + z))
      (polarPair (Geometry.streamVelocity g) z (r, θ)) r := by
  have h : HasDerivAt (fun s => point s θ + z) (Real.cos θ, Real.sin θ) r := by
    simpa only [point, one_mul] using
      (((hasDerivAt_id' r).mul_const (Real.cos θ)).prodMk
        ((hasDerivAt_id' r).mul_const (Real.sin θ))).add_const z
  have hc := (hg.1.differentiable (by simp) (point r θ + z)).hasFDerivAt.comp_hasDerivAt r h
  apply hc.neg.congr_deriv
  change -(fderiv ℝ g (point r θ + z) (Real.cos θ, Real.sin θ)) =
    r * inner ℝ (rotInv (point r θ)) (Geometry.streamVelocity g (point r θ + z))
  rw [expand_derivative, rotInv, radius_point hr]
  simp [Geometry.streamVelocity, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, point]
  field_simp

/-- Euclidean vector of first derivatives for the divergence test. -/
private def gradient (g : Scalar) : Field := fun y => !₂[Dx 0 g y, Dx 1 g y]

private theorem test_gradient (hg : SmoothTest univ g) : SmoothTest univ (gradient g) := by
  refine ⟨?_, hg.2.1.of_isClosed_subset (isClosed_tsupport _) ?_, subset_univ _⟩
  · apply contDiff_euclidean.mpr
    intro i
    fin_cases i <;> simp only [gradient, Fin.zero_eta, Fin.reduceFinMk] <;>
      exact smooth_Dx hg.1 _
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra h
  apply hy
  ext i
  fin_cases i <;> simp [gradient, Dx, fderiv_of_notMem_tsupport ℝ h]

/-- On a fixed circle the divergence test is an angular derivative. -/
private theorem angular_deriv (hg : SmoothTest univ g) (z : Plane) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) :
    HasDerivAt (fun a => r⁻¹ * g (point r a + z))
      (polarPair (gradient g) z (r, θ)) θ := by
  have h : HasDerivAt (fun a => point r a + z) (r * -Real.sin θ, r * Real.cos θ) θ :=
    (((Real.hasDerivAt_cos θ).const_mul r).prodMk
      ((Real.hasDerivAt_sin θ).const_mul r)).add_const z
  have hc := (hg.1.differentiable (by simp) (point r θ + z)).hasFDerivAt.comp_hasDerivAt θ h
  apply (hc.const_mul r⁻¹).congr_deriv
  change r⁻¹ * fderiv ℝ g (point r θ + z) (r * -Real.sin θ, r * Real.cos θ) =
    r * inner ℝ (rotInv (point r θ)) (gradient g (point r θ + z))
  rw [expand_derivative, rotInv, radius_point hr]
  simp [gradient, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, point]
  field_simp

private theorem ray_limit (hg : SmoothTest univ g) (z : Plane) (θ : ℝ) :
    Tendsto (fun r => -g (point r θ + z)) atTop (𝓝 0) := by
  obtain ⟨R,hR,hout⟩ := support_radius hg.2.1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (R + radius z)] with r hr
  have hz : 0 ≤ radius z := Real.sqrt_nonneg _
  have h : 0 < r := by linarith
  have he : radius (point r θ) ≤ radius (point r θ + z) + radius z := by
    simpa [radius] using Annulus.radius_triangle (point r θ + z) (-z)
  rw [radius_point h] at he
  simp [hout _ (show R ≤ radius (point r θ + z) by linarith)]

/-- The distributional curl of the unnormalized kernel at z is 2π times
the Dirac mass at z. The endpoint at infinity vanishes on each ray. -/
theorem kernel_curl (hg : SmoothTest univ g) (z : Plane) :
    (∫ y, inner ℝ (rotInv (y-z)) (Geometry.streamVelocity g y)) = 2 * Real.pi * g z := by
  obtain ⟨hi, he⟩ := polar_pair (Geometry.smoothTest_streamVelocity hg) z
  rw [he, integral_prod_symm _ hi]
  calc
    _ = ∫ _θ in Ioo (-Real.pi) Real.pi, g z := by
      refine integral_congr_ae ?_
      filter_upwards [hi.prod_left_ae] with θ hθ
      have hc : Continuous (fun r => -g (point r θ + z)) :=
        (hg.1.continuous.comp (show Continuous (fun r => point r θ + z) by
          unfold point
          fun_prop)).neg
      rw [integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt
        (fun r hr => radial_deriv hg z hr θ) hθ (ray_limit hg z θ)]
      have hzero : point 0 θ = 0 := by ext <;> simp [point]
      rw [hzero, zero_add, zero_sub, neg_neg]
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
        smul_eq_mul, sub_neg_eq_add, two_mul]

/-- Full turns give no boundary term in the divergence test. -/
private theorem kernel_div (hg : SmoothTest univ g) (z : Plane) :
    (∫ y, inner ℝ (rotInv (y-z)) (gradient g y)) = 0 := by
  obtain ⟨hi, he⟩ := polar_pair (test_gradient hg) z
  rw [he, integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with r hθ hr
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : IntervalIntegrable (fun θ => polarPair (gradient g) z (r, θ))
      volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hθ
  change (∫ θ in Ioo (-Real.pi) Real.pi, polarPair (gradient g) z (r, θ)) = 0
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => angular_deriv hg z hr θ) hint]
  simp [point]

/-- Ordinary weak curl ∂₁v₂ − ∂₂v₁. Both pairings are absolutely integrable. -/
theorem curl (hs : tsupport f ⊆ annulus) (hf : Integrable f) (hg : SmoothTest univ g) :
    Integrable (fun y => curlTerm (biot f y) g y) ∧
    Integrable (fun y => f y * g y) ∧
    (∫ y, curlTerm (biot f y) g y) = ∫ y, f y * g y := by
  obtain ⟨hi, he⟩ := test hs hf (Geometry.smoothTest_streamVelocity hg)
  simp_rw [curlTerm_eq]
  obtain ⟨B,hB⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  refine ⟨hi, hf.mul_bdd hg.1.continuous.aestronglyMeasurable (ae_of_all _ hB), ?_⟩
  simp_rw [he, kernel_curl hg, mul_left_comm (f _) (2 * Real.pi), integral_const_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

theorem divergence (hs : tsupport f ⊆ annulus) (hf : Integrable f) (hg : SmoothTest univ g) :
    ZeroIntegral (fun y => ∑ i, biot f y i * Dx i g y) := by
  obtain ⟨hi, he⟩ := test hs hf (test_gradient hg)
  have hp (y : Plane) : (∑ i, biot f y i * Dx i g y) =
      inner ℝ (biot f y) (gradient g y) := by
    simp [gradient, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
  simp_rw [hp]
  exact ⟨hi, by simp [he, kernel_div hg]⟩

theorem solenoidal (hs : tsupport f ⊆ annulus) (hf : Integrable f) :
    Solenoidal univ (biot f) := by
  intro g hg
  rw [dx, Measure.restrict_univ]
  exact (divergence hs hf hg).2

end Finn.Biot
