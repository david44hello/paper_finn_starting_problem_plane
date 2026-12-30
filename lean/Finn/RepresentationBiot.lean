-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationAnnular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open Vorticity FarSource
open scoped ContDiff

/-! The localized vector field V₀. The weak identity Stream.parts gives
∇ψ = -U(v), hence v = (-∂₂ψ, ∂₁ψ), the negative of Geometry.streamVelocity ψ.
For the ordinary curl ∂₁v₂ - ∂₂v₁ the kernel is (-x₂,x₁)/(2π |x|²). -/

def rotInv (x : Plane) : Vec := (radius x ^ 2)⁻¹ • !₂[-x.2, x.1]

def biot (f : Scalar) (y : Plane) : Vec :=
  (2 * Real.pi)⁻¹ • ∫ z, f z • rotInv (y-z)

private theorem radius_sq (x : Plane) : radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_rotInv (x : Plane) : ‖rotInv x‖ = (radius x)⁻¹ := by
  have hr : 0 ≤ radius x := Real.sqrt_nonneg _
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, inv_pow, radius_sq]
  simp [rotInv, radius_sq, mul_pow, ← mul_add, add_comm]
  by_cases h : x.1 ^ 2 + x.2 ^ 2 = 0
  · simp [h]
  rw [sq (_ + _), mul_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- Inversion has an exact two-point distortion formula. This equality
is used only away from both poles. -/
theorem norm_sub_rotInv {x y : Plane} (hx : 0 < radius x) (hy : 0 < radius y) :
    ‖rotInv x - rotInv y‖ = radius (y-x) / (radius y * radius x) := by
  have hn : 0 ≤ radius (y-x) := Real.sqrt_nonneg _
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, div_pow, mul_pow]
  simp [rotInv]
  field_simp
  simp only [radius_sq, Prod.fst_sub, Prod.snd_sub]
  ring

variable {y : Plane} {f : Scalar} {M : ℝ≥0∞}

theorem biot_integrable (hy : 2 ≤ radius y) (hf : Bound 3 f M) :
    Integrable (fun z => f z • rotInv (y-z)) := by
  have hr : ContDiff ℝ ∞ (fun x : Plane => (!₂[-x.2, x.1] : Vec)) := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hm : Measurable rotInv :=
    (show Measurable fun x => (radius x ^ 2)⁻¹ by unfold radius; fun_prop).smul
      hr.continuous.measurable
  have h := hf.integrable (by norm_num)
  apply (h.norm.mul_const 2).mono'
    (h.aestronglyMeasurable.smul ((hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable))
  apply ae_of_all
  intro z
  by_cases hz : f z = 0
  · simp [hz]
  have ha := hf.support (subset_tsupport _ hz)
  have hb : 1/2 ≤ radius (y-z) := (annulus_separated hy ha).2
  change ‖f z • rotInv (y-z)‖ ≤ ‖f z‖ * 2
  rw [norm_smul, norm_rotInv]
  exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hb).trans
    (by norm_num)) (norm_nonneg _)

theorem biot_cancel (hy : 2 ≤ radius y) (hf : Bound 3 f M) (hz : ZeroIntegral f) :
    biot f y = (2 * Real.pi)⁻¹ • ∫ z, f z • (rotInv (y-z) - rotInv y) := by
  simp_rw [smul_sub]
  rw [integral_sub (biot_integrable hy hf) (hz.1.smul_const _),
    integral_smul_const, hz.2, zero_smul, sub_zero]
  rfl

theorem biot_le (hy : 2 ≤ radius y) (hf : Bound 3 f M) (hz : ZeroIntegral f) :
    ‖biot f y‖ₑ ≤ localized f y := by
  rw [biot_cancel hy hf hz, eNorm_smul]
  have hπ : ‖(2 * Real.pi)⁻¹‖ₑ ≤ 1 := by
    rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_le_one]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  refine (mul_le_of_le_one_left' hπ).trans
    ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_))
  by_cases he : f z = 0
  · simp [he]
  have ha := hf.support (subset_tsupport _ he)
  have hd : 1/2 ≤ radius (y-z) := (annulus_separated hy ha).2
  rw [eNorm_smul, mul_comm, ← ofReal_norm, norm_sub_rotInv (by linarith) (by linarith),
    sub_sub_cancel]

theorem biot_radial (hy : 2 ≤ radius y) (hf : Bound 3 f M) (hz : ZeroIntegral f) :
    ‖biot f y‖ₑ ≤ 6 * (factor 1 3 * M) * ENNReal.ofReal ((radius y ^ 2)⁻¹) :=
  (biot_le hy hf hz).trans (localized_le hy hf)

end Finn.Representation
