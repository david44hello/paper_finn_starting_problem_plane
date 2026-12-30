-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Annulus

open FreeLift
open scoped ContDiff

/-! The spatial difference quotient converges in L^(4/3). This is what
permits testing a merely L⁴-bounded flow against moving test functions. -/

variable {Ω : Set Plane} {g : Field} {r : ℝ} {d : ℝ → ℝ} {c : ℝ}

private theorem compact_dominated {F : ℝ → Field} {S : Set Plane} {B : ℝ}
    (hS : IsCompact S) (hc : ∀ u, Continuous (F u))
    (hb : ∀ᶠ u in 𝓝[≠] r, ∀ x, ‖F u x‖ ≤ B ∧ (x ∉ S → F u x = 0))
    (hl : ∀ x, Tendsto (fun u => F u x) (𝓝[≠] r) (𝓝 0)) :
    Tendsto (fun u => eLpNorm (F u) (4/3) volume) (𝓝[≠] r) (𝓝 0) := by
  let p := (4/3 : ℝ≥0∞).toReal
  have hp : 0 < p := by norm_num [p, ENNReal.toReal_div]
  have hlim : Tendsto (fun u => ∫⁻ x, ‖F u x‖ₑ ^ p) (𝓝[≠] r)
      (𝓝 (∫⁻ _x : Plane, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (S.indicator (fun _ => ENNReal.ofReal B ^ p))
      (Eventually.of_forall fun u => (hc u).measurable.eNorm.pow_const _) ?_ ?_ ?_
    · filter_upwards [hb] with u hu
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, ← ofReal_norm]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hu x).1) hp.le
      · simp [(hu x).2 hx, ENNReal.zero_rpow_of_pos hp]
    · rw [lintegral_indicator hS.measurableSet, setLIntegral_const]
      exact (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
        hS.measure_lt_top).ne
    · refine Eventually.of_forall fun x => ?_
      simpa only [eNorm_zero, ENNReal.zero_rpow_of_pos hp] using (hl x).eNorm.ennrpow_const p
  simp only [lintegral_zero] at hlim
  have h := hlim.ennrpow_const (1/p)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h
  exact h.congr fun u => (eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num : (4 : ℝ≥0∞)/3 ≠ 0) (by finiteness) (hc u).aestronglyMeasurable).symm

def slide (z : Plane) (g : Field) (a : ℝ) : Field := fun x => g (x + a • z)

def direction (z : Plane) (g : Field) : Field := fun x => fderiv ℝ g x z

theorem smooth_direction (z : Plane) (hg : SmoothTest Ω g) :
    SmoothTest Ω (direction z g) :=
  ⟨(hg.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hg.2.1.fderiv_apply ℝ z, (tsupport_fderiv_apply_subset ℝ z).trans hg.2.2⟩

def residual (z : Plane) (g : Field) (d : ℝ → ℝ) (c r u : ℝ) : Field :=
  (u-r)⁻¹ • (slide z g (d u) - slide z g (d r)) - c • slide z (direction z g) (d r)

variable (z : Plane)

private theorem pointwise (hg : SmoothTest Ω g) (hd : HasDerivAt d c r) (x : Plane) :
    Tendsto (fun u => residual z g d c r u x) (𝓝[≠] r) (𝓝 0) := by
  have h₁ : HasDerivAt (fun u => x + (d u • z)) (c • z) r := by
    exact (hd.smul_const z).const_add x
  have h₂ := ((hg.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r h₁
  rw [map_smul] at h₂
  have h := h₂.tendsto_slope.sub_const (c • direction z g (x + (d r • z)))
  unfold direction at h
  rw [sub_self] at h
  simpa only [slope_def_module, residual, Pi.sub_apply, Pi.smul_apply, slide, direction,
    Function.comp_apply] using h

private theorem slope_bound (hg : SmoothTest Ω g) (hd : HasDerivAt d c r) :
    ∃ B : ℝ, ∀ᶠ u in 𝓝[≠] r, ∀ x, ‖residual z g d c r u x‖ ≤ B := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hg.2.1 hg.1 (by simp)
  have hD := smooth_direction z hg
  obtain ⟨A,hA⟩ := hD.2.1.exists_bound_of_continuous hD.1.continuous
  refine ⟨L * ((‖c‖+1) * ‖z‖) + ‖c‖ * A, ?_⟩
  filter_upwards [hd.tendsto_slope.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with u hu
  intro x
  have hl := hL.dist_le_mul (x + (d u • z)) (x + (d r • z))
  rw [dist_eq_norm, dist_add_left] at hl
  have he : dist ((d u • z) : Plane) (d r • z) = ‖d u-d r‖ * ‖z‖ := by
    rw [dist_eq_norm, ← sub_smul, norm_smul]
  rw [he] at hl
  rw [slope_def_module, norm_smul] at hu
  simp only [residual, Pi.sub_apply, Pi.smul_apply, slide]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans ?_
    rw [mul_left_comm, ← mul_assoc ‖(u-r)⁻¹‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)) L.coe_nonneg
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)

private theorem slope_support (hg : SmoothTest Ω g) (hd : HasDerivAt d c r) :
    ∃ S : Set Plane, IsCompact S ∧
      ∀ᶠ u in 𝓝[≠] r, ∀ x ∉ S, residual z g d c r u x = 0 := by
  let I := Icc (d r - 1) (d r + 1)
  let S := (fun p : Plane × ℝ => p.1 - p.2 • z) '' (tsupport g ×ˢ I)
  have hk : IsCompact S := (hg.2.1.prod isCompact_Icc).image (by fun_prop)
  refine ⟨S,hk,?_⟩
  have hi : I ∈ 𝓝 (d r) := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [(hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually hi] with u hu
  intro x hx
  have hz (b : ℝ) (hb : b ∈ I) : x + (b • z) ∉ tsupport g :=
    fun h => hx ⟨(x+(b • z),b),⟨h,hb⟩,add_sub_cancel_right _ _⟩
  have hr := hz (d r) (mem_of_mem_nhds hi)
  simp [residual, slide, image_eq_zero_of_notMem_tsupport (hz _ hu),
    image_eq_zero_of_notMem_tsupport hr, direction, fderiv_of_notMem_tsupport ℝ hr]

theorem residual_limit (hg : SmoothTest Ω g) (hd : HasDerivAt d c r) :
    Tendsto (fun u => eLpNorm (residual z g d c r u) (4/3) volume) (𝓝[≠] r) (𝓝 0) := by
  obtain ⟨S,hS,hs⟩ := slope_support z hg hd
  obtain ⟨B,hb⟩ := slope_bound z hg hd
  refine compact_dominated (B := B) hS (fun u => ?_) ?_ (pointwise z hg hd)
  · have hc := hg.1.continuous
    have hc' := (smooth_direction z hg).1.continuous
    exact (((hc.comp (continuous_id.add continuous_const)).sub
      (hc.comp (continuous_id.add continuous_const))).const_smul _).sub
      ((hc'.comp (continuous_id.add continuous_const)).const_smul _)
  filter_upwards [hb,hs] with u hu hsu
  exact fun x => ⟨hu x,hsu x⟩

def remainder (g : Field) (d : ℝ → ℝ) (c r u : ℝ) : Field :=
  (u-r)⁻¹ • (shift g (d u) - shift g (d r)) - c • shift (Dx 0 g) (d r)

theorem slope_limit (hg : SmoothTest Ω g) (hd : HasDerivAt d c r) :
    Tendsto (fun u => eLpNorm (remainder g d c r u) (4/3) volume) (𝓝[≠] r) (𝓝 0) := by
  have he (a : ℝ) : a • axis 0 = (a,0) := by simp [axis, Prod.smul_mk]
  have ht (f : Field) (a : ℝ) : slide (axis 0) f a = shift f a := by
    unfold slide shift
    rw [he]
  simpa only [residual, ht, show direction (axis 0) g = Dx 0 g from rfl, remainder] using
    residual_limit (axis 0) hg hd

end Finn.Annulus
