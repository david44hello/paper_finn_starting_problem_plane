-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StationaryBoostSample

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryBoost.Interior

/-! The change of a local average with respect to its radius is a sum
of stress averages. Use squared radii when integrating back to zero. -/

variable {Ω : Set Plane} {U : Field} {F : Force} {x : Plane} {s R : ℝ} {i : Fin 2}

private theorem scaled_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Plane → E} (hm : SmoothTest unitDisk m) (hs : 0 < s)
    (hb : Metric.closedBall x s ⊆ Ω) : SmoothTest Ω (atScale m x s) := by
  have ht : tsupport (atScale m x s) ⊆ Metric.closedBall x s := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    have h : s⁻¹ • (y-x) ∈ unitDisk := hm.2.2 (subset_tsupport m hy)
    rw [unitDisk, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs, mul_one] at h
    rwa [Metric.mem_closedBall, dist_eq_norm]
  exact ⟨hm.1.comp ((contDiff_id.sub contDiff_const).const_smul _),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hb⟩

private theorem scaled_Dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Plane → E} (hm : ContDiff ℝ ∞ m) (x : Plane) (s : ℝ) (j : Fin 2) :
    Dx j (atScale m x s) = s⁻¹ • atScale (Dx j m) x s := by
  funext y
  have h := ((hm.differentiable (by simp) _).hasFDerivAt.comp y
    (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul s⁻¹)).fderiv
  change fderiv ℝ (m ∘ (s⁻¹ • fun z => id z - x)) y (axis j) = _
  rw [h]
  simp [atScale,Dx]

private theorem scaled_Dx₂ (P : Profile i) (x : Plane) (s : ℝ) (j : Fin 2) (y : Plane) :
    Dx j (Dx j (atScale P.v x s)) y = (s^2)⁻¹ • Dx j (Dx j P.v) (s⁻¹ • (y-x)) := by
  have h := testDx P.sol j
  have hc : ContDiff ℝ ∞ (atScale (Dx j P.v) x s) :=
    h.1.comp ((contDiff_id.sub contDiff_const).const_smul _)
  rw [scaled_Dx P.sol.1, SteadyWeak.dx_scale hc, scaled_Dx h.1, Pi.smul_apply,
    Pi.smul_apply, smul_smul, ← sq, inv_pow]
  rfl

private theorem scaled_div (P : Profile i) (x : Plane) (s : ℝ) (y : Plane) :
    divV (atScale P.v x s) y = 0 := by
  have h := P.div (s⁻¹ • (y-x))
  unfold divV at h ⊢
  simp only [scaled_Dx P.sol.1, Pi.smul_apply, atScale, PiLp.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, h, mul_zero]

private theorem split (P : Profile i) (x : Plane) (s : ℝ) (y : Plane) (w : Vec) :
    (s^2)⁻¹ * inner ℝ w (atScale (dilation P.m) x s y) =
      ∑ j, (inner ℝ w (Dx j (Dx j (atScale P.v x s)) y) +
        s⁻¹ * (w j * Dx j (atScale P.p x s) y)) := by
  simp only [scaled_Dx₂ P, scaled_Dx P.pot.1, Pi.smul_apply, atScale, P.identity,
    lap, inner_sum, real_inner_smul_right, smul_eq_mul, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem scale_balance (h : Stokes Ω U F) (P : Profile i)
    (hs : 0 < s) (hb : Metric.closedBall x s ⊆ Ω) :
    -s⁻¹ * sample U (dilation P.m) x s =
      ∑ j, sample (fun y => F y j) (Dx j P.v) x s := by
  let v := atScale P.v x s
  let p := atScale P.p x s
  have hv := scaled_test P.sol hs hb
  have hp := scaled_test P.pot hs hb
  have hi (j) := int_dot h.velocity (testDx (testDx hv j) j)
  have hg (j) := int_coordinate h.velocity (testDx hp j) j
  have he : sample U (dilation P.m) x s = ∑ j, ∫ y, inner ℝ (U y) (Dx j (Dx j v) y) := by
    rw [sample_eq _ _ _ hs]
    simp_rw [split P x s]
    rw [integral_finsetSum _ (fun j _ => (hi j).fun_add ((hg j).const_mul _))]
    simp_rw [fun j => integral_add (hi j) ((hg j).const_mul s⁻¹), integral_const_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.free _ hp, mul_zero, add_zero]
  have hm := h.momentum _ hv (scaled_div P x s)
  rw [Finset.sum_add_distrib] at hm
  have hf (j) : sample (fun y => F y j) (Dx j P.v) x s =
      s⁻¹ * (∫ y, inner ℝ (F y j) (Dx j v y)) := by
    rw [sample_eq _ _ _ hs, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [v, scaled_Dx P.sol.1, Pi.smul_apply, real_inner_smul_right]
    ring
  simp_rw [he,hf]
  rw [← Finset.mul_sum, neg_mul, ← mul_neg, neg_eq_of_add_eq_zero_right hm]

def layer (A m : Field) (x : Plane) (t : ℝ) := (2*t) * sample A m x (t^2)

def potential (A m : Field) (R : ℝ) (x : Plane) := ∫ t in Ioc 0 R, layer A m x t

theorem layer_cont {A m : Field} (hA : Continuous A) (hm : SmoothTest unitDisk m) (x : Plane) :
    Continuous (layer A m x) :=
  (continuous_const.mul continuous_id).mul
    ((sample_cont hA hm).comp (continuous_const.prodMk (continuous_id.pow 2)))

theorem formula (h : Stokes Ω U F) (P : Profile i)
    (hu : Continuous U) (hc : HasCompactSupport U) (hf : ∀ j, Continuous (fun y => F y j))
    (hR : 0 < R) (hb : Metric.closedBall x (R^2) ⊆ Ω) :
    P.mass * U x i = sample U P.m x (R^2) -
      ∑ j, potential (fun y => F y j) (Dx j P.v) R x := by
  let g := fun t : ℝ => sample U P.m x (t^2)
  let f := fun t : ℝ => ∑ j, layer (fun y => F y j) (Dx j P.v) x t
  have hg : Continuous g := (sample_cont hu P.test).comp
    (continuous_const.prodMk (continuous_id.pow 2))
  have hl (j) := layer_cont (hf j) (testDx P.sol j) x
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt g (f t) t := by
    have ht₂ := pow_pos ht.1 2
    have hh := (sample_scale hu hc P.test x ht₂).comp (h := fun r => r^2) t
      ((hasDerivAt_id' t).pow 2)
    rw [scale_balance h P ht₂ ((Metric.closedBall_subset_closedBall
      (pow_le_pow_left₀ ht.1.le ht.2.le 2)).trans hb)] at hh
    simpa [g,f,layer,mul_add,mul_comm] using! hh
  have hi : Continuous f := continuous_finsetSum _ fun j _ => hl j
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hg.continuousOn
    hd (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hR.le] at he
  have hz : g 0 = P.mass * U x i := by
    simpa [g,sample] using P.integral (U x)
  unfold f at he
  rw [integral_finsetSum _ (fun j _ => ((hl j).intervalIntegrable 0 R).1), hz] at he
  exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp he.symm).symm

end Finn.StationaryBoost.Interior
