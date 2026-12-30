-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FreeLiftKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.FreeLift

open Finn.Weak Finn.Tested

/-! Transfer the derivatives of the backward kernel to the compactly
supported lift. Each of the two second derivatives uses two integrations
by parts on the plane. -/

variable {E : Field} {K : Plane → ℝ} {t r : ℝ}

private theorem smooth_dx_scalar (hK : ContDiff ℝ ∞ K) (i : Fin 2) :
    ContDiff ℝ ∞ (Dx i K) :=
  (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem int_smul (hK : Continuous K) (hE : SmoothTest univ E) :
    Integrable (fun y => K y • E y) :=
  (hK.smul hE.1.continuous).integrable_of_hasCompactSupport hE.2.1.smul_left

private theorem ibp (hK : ContDiff ℝ ∞ K) (hE : SmoothTest univ E) (i : Fin 2) :
    (∫ y, Dx i K y • E y) = -∫ y, K y • Dx i E y := by
  symm
  rw [neg_eq_iff_eq_neg]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := K) (g := E) (v := axis i)
    (int_smul (smooth_dx_scalar hK i).continuous hE)
    (int_smul hK.continuous (smooth_Dx hE i)) (int_smul hK.continuous hE)
    (fun _ _ => hK.differentiable (by simp) _)
    (fun _ _ => hE.1.differentiable (by simp) _)

private theorem ibp_twice (hK : ContDiff ℝ ∞ K) (hE : SmoothTest univ E) (i : Fin 2) :
    (∫ y, Dx i (Dx i K) y • E y) = ∫ y, K y • Dx i (Dx i E) y := by
  rw [ibp (smooth_dx_scalar hK i) hE, ibp hK (smooth_Dx hE i), neg_neg]

theorem smooth_rhs (hE : Lift E) (a : ℝ) : SmoothTest univ (a • Dx 0 E - lap E) := by
  have he : SmoothTest univ E := ⟨hE.1, hE.2.1, subset_univ _⟩
  have hd := smooth_Dx he 0
  have h0 := smooth_Dx hd 0
  have h1 := smooth_Dx (smooth_Dx he 1) 1
  rw [show lap E = Dx 0 (Dx 0 E) + Dx 1 (Dx 1 E) by funext y; simp [lap, Fin.sum_univ_two]]
  exact ⟨(contDiff_const.smul hd.1).sub (h0.1.add h1.1),
    hd.2.1.smul_left.sub (h0.2.1.add h1.2.1), subset_univ _⟩

/-- The integrated backward operator is the forward drift minus the Laplacian. -/
private theorem transfer (hK : ContDiff ℝ ∞ K) (hE : SmoothTest univ E) (a : ℝ) :
    (∫ y, (-a * Dx 0 K y - (Dx 0 (Dx 0 K) y + Dx 1 (Dx 1 K) y)) • E y) =
      ∫ y, K y • (a • Dx 0 E - lap E) y := by
  have i₁ := int_smul (smooth_dx_scalar hK 0).continuous hE
  have i₂ (i : Fin 2) :=
    int_smul (smooth_dx_scalar (smooth_dx_scalar hK i) i).continuous hE
  have j₁ := int_smul hK.continuous (smooth_Dx hE 0)
  have j₂ (i : Fin 2) := int_smul hK.continuous (smooth_Dx (smooth_Dx hE i) i)
  simp only [sub_smul, mul_smul, add_smul, Pi.sub_apply, Pi.smul_apply,
    lap, Fin.sum_univ_two, smul_sub, smul_add]
  simp_rw [smul_comm (K _) a]
  have hi := integral_sub (i₁.smul (-a)) ((i₂ 0).add (i₂ 1))
  have hj := integral_sub (j₁.smul a) ((j₂ 0).add (j₂ 1))
  simp only [Pi.smul_apply, Pi.add_apply] at hi hj
  rw [hi, integral_smul,
    integral_add (i₂ 0) (i₂ 1), ibp_twice hK hE, ibp_twice hK hE, ibp hK hE,
    hj, integral_smul,
    integral_add (j₂ 0) (j₂ 1), neg_smul, smul_neg, neg_neg]

theorem continuous_rate (h : Speed) (t r : ℝ) (z : Plane) : Continuous (rate h t r z) := by
  have hc := (smooth_kernel (t-r) (displacement h t r) z).continuous
  unfold rate
  refine hc.mul ?_
  simp only [div_eq_mul_inv]
  fun_prop

theorem spatial_pairing (hE : Lift E) (h : Speed) (hrt : r < t) (z : Plane) (v : Vec) :
    (∫ y, rate h t r z y * inner ℝ v (E y)) =
      ∫ y, kernel (t-r) (displacement h t r) z y * inner ℝ v ((h r • Dx 0 E - lap E) y) := by
  have he : SmoothTest univ E := ⟨hE.1, hE.2.1, subset_univ _⟩
  have hk := smooth_kernel (t-r) (displacement h t r) z
  simp_rw [← real_inner_smul_right]
  rw [integral_inner (int_smul (continuous_rate h t r z) he),
    integral_inner (int_smul hk.continuous (smooth_rhs hE (h r)))]
  simp_rw [backward h hrt z]
  rw [transfer hk he]

end Finn.FreeLift
