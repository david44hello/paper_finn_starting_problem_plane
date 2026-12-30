-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Finn.PlaneUnique
open Vorticity

/-! The fixed-time identification on the whole plane.  Convolving both
components with the same scalar test turns the two distributional identities
into the Cauchy-Riemann equations. -/

variable {p : ℝ≥0∞} {f g : Scalar} {u v : Field}

def regularize (f g : Scalar) : Scalar :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g

/-- Only the part of the velocity on a translate of the reflected support
contributes to the convolution. Its Lᵖ norm tends to zero at infinity. -/
theorem decay (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume)
    (hg : SmoothTest univ g) :
    Tendsto (regularize f g) (cocompact Plane) (𝓝 0) := by
  let K (x : Plane) := (fun y => x - y) ⁻¹' tsupport g
  have hK (x : Plane) : MeasurableSet (K x) :=
    (isClosed_tsupport g).measurableSet.preimage (by fun_prop)
  let F (x : Plane) := (K x).indicator f
  have hm (x : Plane) : AEStronglyMeasurable (F x) volume :=
    hf.aestronglyMeasurable.indicator (hK x)
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hp' := ENNReal.toReal_pos hp0 ht
  have : (cocompact Plane).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact]
    infer_instance
  have hl : Tendsto (fun x => ∫⁻ y, ‖F x y‖ₑ ^ p.toReal)
      (cocompact Plane) (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure Plane))]
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun y => ‖f y‖ₑ ^ p.toReal)
      (Eventually.of_forall fun x => (hm x).eNorm.pow_const _) ?_
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 ht hf.eLpNorm_lt_top).ne ?_
    · refine Eventually.of_forall fun x => ae_of_all _ fun y => ?_
      by_cases h : y ∈ K x <;> simp [F, h, ENNReal.zero_rpow_of_pos hp']
    · refine ae_of_all _ fun y => tendsto_const_nhds.congr' ?_
      have he : Tendsto (fun x => x - y) (cocompact Plane) (cocompact Plane) :=
        (Homeomorph.subRight y).isClosedEmbedding.tendsto_cocompact
      filter_upwards [he (hg.2.1.isCompact.compl_mem_cocompact)] with x hx
      have hn : x ∉ {x | y ∈ K x} := hx
      simp [F, show y ∉ K x from hn, ENNReal.zero_rpow_of_pos hp']
  have h0 : Tendsto (fun x => eLpNorm (F x) p volume) (cocompact Plane) (𝓝 0) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ht (hm _)]
    simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp')] using
      hl.ennrpow_const (1 / p.toReal)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hq : MemLp g p.conjExponent volume :=
    hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  have : p.HolderConjugate p.conjExponent := .conjExponent hp
  have h1 := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.const_mul (a := ‖L‖ₑ) h0 (.inr (by finiteness)))
    (.inr hq.eLpNorm_ne_top)
  rw [mul_zero, zero_mul] at h1
  refine tendsto_zero_iff_eNorm_tendsto_zero.mpr
    (tendsto_const_nhds.squeeze h1 (fun _ => bot_le) fun x => ?_)
  have he : regularize f g x = regularize (F x) g x := by
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change f y * g (x - y) = F x y * g (x - y)
    by_cases h : y ∈ K x
    · simp [F, h]
    · simp [image_eq_zero_of_notMem_tsupport (show x - y ∉ tsupport g from h)]
  rw [he]
  exact eNorm_convolution_le L (hm x) hq.aestronglyMeasurable x

theorem deriv_regularize (hf : LocallyIntegrable f) (hg : SmoothTest univ g)
    (x : Plane) (i : Fin 2) :
    Dx i (regularize f g) x = regularize f (Dx i g) x := by
  have hg' : ContDiff ℝ 1 g := hg.1.of_le (by simp)
  unfold Dx regularize
  rw [(hg.2.1.hasFDerivAt_convolution_right _ hf hg' x).fderiv,
    convolution_precompR_apply _ hf (hg.2.1.fderiv ℝ) (hg'.continuous_fderiv one_ne_zero)]

theorem diff_regularize (hf : LocallyIntegrable f) (hg : SmoothTest univ g) :
    Differentiable ℝ (regularize f g) :=
  fun x => (hg.2.1.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf (hg.1.of_le (by simp)) x).differentiableAt

private theorem liouville (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf0 : Tendsto f (cocompact Plane) (𝓝 0)) (hg0 : Tendsto g (cocompact Plane) (𝓝 0))
    (hd : ∀ x, Dx 0 f x + Dx 1 g x = 0) (hc : ∀ x, -Dx 0 g x + Dx 1 f x = 0)
    (x : Plane) : f x = 0 ∧ g x = 0 := by
  let e := Complex.equivRealProdCLM
  let F : ℂ → ℂ := fun z => e.symm (f (e z), -g (e z))
  have hF : Differentiable ℂ F := by
    intro z
    have h := e.symm.hasFDerivAt.comp z
      (((hf (e z)).hasFDerivAt.prodMk (hg (e z)).hasFDerivAt.neg).comp z e.hasFDerivAt)
    refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨h.differentiableAt, ?_⟩
    change HasFDerivAt F _ z at h
    rw [h.fderiv]
    change e.symm (Dx 1 f (e z), -Dx 1 g (e z)) =
      Complex.I * e.symm (Dx 0 f (e z), -Dx 0 g (e z))
    apply Complex.ext
    · change Dx 1 f (e z) = _
      rw [Complex.mul_re, Complex.I_re, Complex.I_im]
      change _ = 0 * Dx 0 f (e z) - 1 * (-Dx 0 g (e z))
      linarith [hc (e z)]
    · change -Dx 1 g (e z) = _
      rw [Complex.mul_im, Complex.I_re, Complex.I_im]
      change _ = 0 * (-Dx 0 g (e z)) + 1 * Dx 0 f (e z)
      linarith [hd (e z)]
  have h0 : Tendsto F (cocompact ℂ) (𝓝 0) := by
    have he := e.toHomeomorph.isClosedEmbedding.tendsto_cocompact
    have hh := e.symm.continuous.continuousAt.tendsto.comp
      ((hf0.comp he).prodMk_nhds (hg0.comp he).neg)
    simpa [F, Function.comp_def, show e.symm (0,0) = 0 from map_zero e.symm] using hh
  have hz := congrArg e (congrFun (hF.eq_const_of_tendsto_cocompact h0) (e.symm x))
  simpa [F, Prod.ext_iff] using hz


theorem reflect_test (hg : SmoothTest univ g) (x : Plane) :
    SmoothTest univ (fun y => g (x - y)) :=
  ⟨hg.1.comp (contDiff_const.sub contDiff_id),
    hg.2.1.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩

theorem Dx_reflect (hg : SmoothTest univ g) (x y : Plane) (i : Fin 2) :
    Dx i (fun z => g (x - z)) y = -Dx i g (x - y) := by
  have h := ((hg.1.differentiable (by simp) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y)))
  change HasFDerivAt (fun z => g (x - z)) _ y at h
  simp [Dx, h.fderiv]

def component (u : Field) (i : Fin 2) : Scalar := fun x => u x i

theorem integrable_mul_Dx (hf : LocallyIntegrable f) (hg : SmoothTest univ g) (i : Fin 2) :
    Integrable (fun y => f y * Dx i g y) :=
  hf.integrable_smul_right_of_hasCompactSupport (smooth_Dx hg.1 i).continuous
    (hg.2.1.fderiv_apply ℝ (axis i))

private theorem pairing (hf : LocallyIntegrable f) (hg : SmoothTest univ g) (x : Plane)
    (i : Fin 2) :
    (∫ y, f y * Dx i (fun z => g (x - z)) y) = -Dx i (regularize f g) x := by
  rw [deriv_regularize hf hg, regularize, convolution_mul, ← integral_neg]
  simp_rw [Dx_reflect hg, mul_neg]

private theorem cr (hp : 1 ≤ p) (hu : MemLp u p volume) (hd : Solenoidal univ u)
    (hc : ∀ g, SmoothTest univ g → (∫ y, curlTerm (u y) g y) = 0)
    (hg : SmoothTest univ g) (x : Plane) :
    Dx 0 (regularize (component u 0) g) x + Dx 1 (regularize (component u 1) g) x = 0 ∧
    -Dx 0 (regularize (component u 1) g) x + Dx 1 (regularize (component u 0) g) x = 0 := by
  have hi (i : Fin 2) : LocallyIntegrable (component u i) :=
    (hu.eval_piLp i).locallyIntegrable hp
  have h := reflect_test hg x
  have a := hd _ h
  have b := hc _ h
  simp only [dx, Measure.restrict_univ, Fin.sum_univ_two] at a
  simp [curlTerm, Fin.sum_univ_two, U] at b
  unfold component at *
  rw [integral_add (integrable_mul_Dx (hi 0) h 0) (integrable_mul_Dx (hi 1) h 1),
    pairing (hi 0) hg, pairing (hi 1) hg] at a
  have hn : Integrable (fun y => -(u y 1 * Dx 0 (fun z => g (x - z)) y)) :=
    (integrable_mul_Dx (hi 1) h 0).neg
  rw [integral_add hn (integrable_mul_Dx (hi 0) h 1),
    integral_neg, pairing (hi 1) hg, pairing (hi 0) hg] at b
  constructor <;> linarith


/-- A solenoidal field with zero distributional curl on the whole plane
vanishes if it belongs to any finite Lᵖ space, p ≥ 1. -/
theorem ae_zero (hp : 1 ≤ p) (ht : p ≠ ⊤) (hu : MemLp u p volume)
    (hd : Solenoidal univ u)
    (hc : ∀ g, SmoothTest univ g → (∫ y, curlTerm (u y) g y) = 0) :
    u =ᵐ[volume] 0 := by
  have hi (i : Fin 2) : MemLp (component u i) p volume := hu.eval_piLp i
  have hz (i : Fin 2) : ∀ᵐ y, component u i y = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hi i).locallyIntegrable hp)
    intro φ hφ hk
    have hg := reflect_test (g := φ) ⟨hφ, hk, subset_univ _⟩ 0
    have h := liouville (diff_regularize ((hi 0).locallyIntegrable hp) hg)
      (diff_regularize ((hi 1).locallyIntegrable hp) hg)
      (decay hp ht (hi 0) hg) (decay hp ht (hi 1) hg)
      (fun x => (cr hp hu hd hc hg x).1) (fun x => (cr hp hu hd hc hg x).2) 0
    have he : regularize (component u i) (fun y => φ (0 - y)) 0 = 0 := by
      fin_cases i
      · exact h.1
      · exact h.2
    simpa [regularize, convolution_mul, mul_comm] using he
  filter_upwards [ae_all_iff.mpr hz] with y hy
  ext i
  exact hy i

theorem curl_sub (hp : 1 ≤ p) (hu : MemLp u p volume) (hv : MemLp v p volume)
    (hg : SmoothTest univ g) :
    (∫ y, curlTerm ((u - v) y) g y) =
      (∫ y, curlTerm (u y) g y) - (∫ y, curlTerm (v y) g y) := by
  have hi (w : Field) (hw : MemLp w p volume) :
      Integrable (fun y => curlTerm (w y) g y) := by
    simp only [curlTerm, Fin.sum_univ_two, U, ↓reduceIte, one_ne_zero, neg_mul]
    exact (integrable_mul_Dx ((hw.eval_piLp 1).locallyIntegrable hp) hg 0).neg.add
      (integrable_mul_Dx ((hw.eval_piLp 0).locallyIntegrable hp) hg 1)
  rw [← integral_sub (hi u hu) (hi v hv)]
  simp only [curlTerm_eq, Pi.sub_apply, inner_sub_left]

/-- Whole-plane recovery from curl, in particular for p = 2 and p = 4.
Only the two spatial identities and Lᵖ membership are used. -/
theorem ae_eq_of_curl (hp : 1 ≤ p) (ht : p ≠ ⊤) (hu : MemLp u p volume)
    (hv : MemLp v p volume) (hdu : Solenoidal univ u) (hdv : Solenoidal univ v)
    (hc : ∀ g, SmoothTest univ g →
      (∫ y, curlTerm (u y) g y) = ∫ y, curlTerm (v y) g y) :
    u =ᵐ[volume] v := by
  have hd : Solenoidal univ (u - v) := by
    intro g hg
    have hi (w : Field) (hw : MemLp w p volume) :
        Integrable (fun y => ∑ i, w y i * Dx i g y) :=
      integrable_finsetSum _ fun i _ =>
        integrable_mul_Dx ((hw.eval_piLp i).locallyIntegrable hp) hg i
    have a := hdu _ hg
    have b := hdv _ hg
    simp only [dx, Measure.restrict_univ, Pi.sub_apply, PiLp.sub_apply, sub_mul,
      Finset.sum_sub_distrib] at a b ⊢
    rw [integral_sub (hi u hu) (hi v hv), a, b, sub_zero]
  have h := ae_zero hp ht (hu.sub hv) hd (fun g hg =>
    (curl_sub hp hu hv hg).trans (sub_eq_zero.mpr (hc g hg)))
  exact h.mono fun _ hy => sub_eq_zero.mp hy

end Finn.PlaneUnique
