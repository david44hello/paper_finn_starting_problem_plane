-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Convolution
namespace Finn.StokesColumnProof
open ContinuousLinearMap

/-! Whole-plane regularization for the mixed graph norm. The kernels
act on both zero extensions. We only need the first weak derivative. -/

variable {p : ℝ≥0∞} {f w : Field}

/-- Jensen followed by Tonelli, for measurable translates of an Lᵖ field. -/
private theorem average_le (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hp : 1 ≤ p) (ht : p ≠ ⊤) {F : Plane → Field}
    (hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ))
    {C : ℝ≥0∞} (hC : ∀ᵐ z ∂μ, eLpNorm (fun y => F y z) p volume ≤ C) :
    eLpNorm (fun y => ∫ z, F y z ∂μ) p volume ≤ C := by
  have h0 := (zero_lt_one.trans_le hp).ne'
  have hpos := ENNReal.toReal_pos h0 ht
  have hμ : AEStronglyMeasurable (fun y => ∫ z, F y z ∂μ) volume := hm.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht hμ,
    one_div, ENNReal.rpow_inv_le_iff hpos]
  calc
    _ ≤ ∫⁻ y, ∫⁻ z, ‖F y z‖ₑ ^ p.toReal ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hm.prodMk_left] with y hy
      have h : ‖∫ z, F y z ∂μ‖ₑ ≤ eLpNorm (F y) p μ :=
        (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp))
      change AEStronglyMeasurable (F y) μ at hy
      rw [eLpNorm_eq_eLpNorm' h0 ht hy] at h
      rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hpos]
      exact ENNReal.rpow_le_rpow h hpos.le
    _ = ∫⁻ z, ∫⁻ y, ‖F y z‖ₑ ^ p.toReal ∂volume ∂μ :=
      lintegral_lintegral_swap (hm.eNorm.pow_const _)
    _ ≤ ∫⁻ _z, C ^ p.toReal ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hm.prodMk_right, hC] with z hz h
      change AEStronglyMeasurable (fun y => F y z) volume at hz
      rw [eLpNorm_eq_eLpNorm' h0 ht hz] at h
      rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hpos]
      exact ENNReal.rpow_le_rpow h hpos.le
    _ = _ := by simp

variable (b : ContDiffBump (0 : Plane))

def mollify (f : Field) : Field := b.normed volume ⋆[lsmul ℝ ℝ, volume] f

private def mass : Measure Plane :=
  volume.withDensity (fun x => ENNReal.ofReal (b.normed volume x))

private theorem probability : IsProbabilityMeasure (mass b) := by
  constructor
  rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed
      (Eventually.of_forall b.nonneg_normed), b.integral_normed, ENNReal.ofReal_one]

private theorem mass_integral (f : Field) :
    (∫ z, f z ∂mass b) = ∫ z, b.normed volume z • f z := by
  rw [mass, integral_withDensity_eq_integral_toReal_smul
    b.continuous_normed.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (b.nonneg_normed _)]

private theorem shift_meas (hf : MemLp f p volume) :
    AEStronglyMeasurable (fun x : Plane × Plane => f (x.1 - x.2)) (volume.prod (mass b)) := by
  let := probability b
  exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub volume (mass b))

theorem mollify_mem (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) :
    MemLp (mollify b f) p volume := by
  let := probability b
  have h : mollify b f = fun y => ∫ z, f (y-z) ∂mass b := by
    funext y
    rw [mass_integral]
    rfl
  rw [h, memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne']
  refine (average_le (mass b) hp ht (F := fun y z => f (y-z)) (shift_meas b hf)
    ?_).trans_lt hf.eLpNorm_lt_top
  exact ae_of_all _ fun z => (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    (measurePreserving_sub_right volume z)).le

private theorem mollify_bound (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume)
    {C : ℝ≥0∞} (hc : ∀ z ∈ Function.support (b.normed volume),
      eLpNorm (fun y => f (y-z) - f y) p volume ≤ C) :
    eLpNorm (mollify b f - f) p volume ≤ C := by
  let := probability b
  let F := fun y z => f (y-z) - f y
  have he : mollify b f - f = fun y => ∫ z, F y z ∂mass b := by
    funext y
    have hi : Integrable (fun z => b.normed volume z • f (y-z)) :=
      b.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) b.continuous_normed
        (hf.locallyIntegrable hp) y
    simp only [Pi.sub_apply, mollify, convolution_lsmul, mass_integral, F, smul_sub,
      integral_sub hi (b.integrable_normed.smul_const (f y)), b.integral_normed_smul]
  rw [he]
  apply average_le (mass b) hp ht (F := F) ((shift_meas b hf).sub hf.aestronglyMeasurable.comp_fst)
  rw [mass, ae_withDensity_iff b.continuous_normed.measurable.ennreal_ofReal]
  exact ae_of_all _ fun z hz => hc z fun h => hz (by rw [h, ENNReal.ofReal_zero])

private theorem shift_limit (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) :
    Tendsto (fun z => eLpNorm (fun y => f (y-z) - f y) p volume) (𝓝 0) (𝓝 0) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (p ≠ ⊤) := ⟨ht⟩
  have hc : Continuous (fun z : Plane => DomAddAct.mk (-z) +ᵥ hf.toLp f) :=
    (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  have hl := (hc.tendsto 0).edist (tendsto_const_nhds (x := hf.toLp f))
  simp only [neg_zero, DomAddAct.mk_zero, zero_vadd, edist_self] at hl
  refine hl.congr fun z => ?_
  rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
  simp [sub_eq_add_neg, add_comm]
  rfl

theorem mollify_limit {B : ℕ → ContDiffBump (0 : Plane)}
    (hB : Tendsto (fun n => (B n).rOut) atTop (𝓝 0))
    (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) :
    Tendsto (fun n => eLpNorm (mollify (B n) f - f) p volume) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun ε hε => ?_⟩
  obtain ⟨c,hc,hc'⟩ := exists_between hε
  have he := (shift_limit hp ht hf).eventually (gt_mem_nhds hc)
  have hs := ContDiffBump.tendsto_support_normed_smallSets (μ := volume) hB
  filter_upwards [hs (eventually_smallSets_subset.mpr he)] with n hn
  exact (mollify_bound _ hp ht hf (fun z hz => (hn hz).le)).trans_lt hc'

theorem mollify_smooth (hf : LocallyIntegrable f) : ContDiff ℝ ∞ (mollify b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hf

/-- Differentiate the kernel and use a reflected compact test in the
weak derivative law. Neither input needs a continuous representative. -/
theorem mollify_dx (hf : LocallyIntegrable f) (hw : LocallyIntegrable w)
    (hd : ∀ g, SmoothTest univ g → pairing univ w g = -pairing univ f (Dx 0 g)) :
    Dx 0 (mollify b f) = mollify b w := by
  let k := b.normed volume
  let L : Vec →L[ℝ] ℝ →L[ℝ] Vec := (lsmul ℝ ℝ).flip
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hk₁ : ContDiff ℝ 1 k := hk.of_le (by simp)
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  funext x
  have he : Dx 0 (mollify b f) x = ∫ y, Dx 0 k (x-y) • f y := by
    unfold Dx mollify
    rw [← convolution_flip, (hc.hasFDerivAt_convolution_right L hf hk₁ x).fderiv,
      convolution_precompR_apply L hf (hc.fderiv ℝ) (hk₁.continuous_fderiv one_ne_zero)]
    rfl
  have hi : Integrable (fun y => Dx 0 k (x-y) • f y) :=
    (hc.fderiv_apply ℝ (axis 0)).convolutionExists_right L hf
      ((hk₁.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
  have hj : Integrable (fun y => k (x-y) • w y) :=
    hc.convolutionExists_right L hw hk.continuous x
  rw [he, mollify, convolution_lsmul_swap]
  apply ext_inner_left ℝ
  intro c
  rw [← integral_inner hi, ← integral_inner hj]
  let j := fun y => k (x-y)
  have hj' : ContDiff ℝ ∞ j := hk.comp (contDiff_const.sub contDiff_id)
  have hjc : HasCompactSupport j := hc.comp_homeomorph (Homeomorph.subLeft x)
  have ht : SmoothTest univ (fun y => j y • c) :=
    ⟨hj'.smul contDiff_const, hjc.smul_right, subset_univ _⟩
  have hD (y : Plane) : Dx 0 (fun z => j z • c) y = -(Dx 0 k (x-y) • c) := by
    have hjd := ((hk.differentiable (by simp) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y))).fderiv
    change fderiv ℝ j y = _ at hjd
    rw [Dx, fderiv_smul_const (hj'.differentiable (by simp) y), hjd]
    simp [Dx]
  have h := hd _ ht
  simp only [pairing, dx, Measure.restrict_univ, hD, inner_neg_right, integral_neg, neg_neg] at h
  simpa only [j, k, real_inner_smul_right, real_inner_comm c] using h.symm

end Finn.StokesColumnProof
