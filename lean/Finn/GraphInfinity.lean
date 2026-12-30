-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.CutoffDensity
public import Finn.DirichletError
public import Finn.Dilation
public import Finn.SpatialScale
public import Finn.StreamAnnular
public import Finn.StreamParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.GraphInfinity

open Finn.Geometry Vorticity

/-! Approximation at infinity in the velocity and gradient norms. Center
the stream separately on each dilated annulus before multiplying by a
cutoff. This controls the derivative of the cutoff by the velocity tail. -/

variable {v : Field} {ψ χ : Scalar} {R : ℝ}

private theorem radius_smul {a : ℝ} (ha : 0 ≤ a) (x : Plane) :
    radius (a • x) = a * radius x := by
  change Real.sqrt ((a * x.1)^2 + (a * x.2)^2) = a * radius x
  rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
  rfl

def shell (R : ℝ) : Set Plane := (fun x : Plane => R⁻¹ • x) ⁻¹' annulus

theorem measurable_shell (R : ℝ) : MeasurableSet (shell R) :=
  (measurableSet_Ioo.preimage continuous_radius.measurable).preimage
    (by fun_prop)

theorem shell_subset (hR : 0 < R) : shell R ⊆ (disk R)ᶜ := by
  intro x hx
  have h : 1 < radius (R⁻¹ • x) := hx.1
  rw [radius_smul (by positivity), lt_inv_mul_iff₀ hR, mul_one] at h
  exact not_lt_of_ge h.le

private theorem pullback_norm {E : Type} [NormedAddCommGroup E]
    (hR : 0 < R) (f : Plane → E) :
    eLpNorm (fun x => f (R • x)) 2 (dx annulus) =
      ENNReal.ofReal R⁻¹ * eLpNorm f 2 (dx (shell R)) := by
  have he : exterior annulusᶜ R = shell R := by
    ext x
    change (x ∉ (fun y : Plane => R • y) '' annulusᶜ) ↔ R⁻¹ • x ∈ annulus
    constructor
    · intro hx
      by_contra hn
      exact hx ⟨R⁻¹ • x, hn, smul_inv_smul₀ hR.ne' x⟩
    · rintro hx ⟨y,hy,rfl⟩
      rw [inv_smul_smul₀ hR.ne'] at hx
      exact hy hx
  have hp : -2 * ((2 : ℝ≥0∞)⁻¹).toReal = -1 := by norm_num [ENNReal.toReal_inv]
  simpa only [compl_compl, he, hp, Real.rpow_neg_one] using
    Dilation.dilation_norm annulusᶜ hR f 2

-- StreamBuild uses the opposite rotation from Geometry.streamVelocity.

private theorem weak_stream (hψ : ContDiff ℝ ∞ ψ) :
    StreamBuild.Weak (-streamVelocity ψ) ψ := by
  intro i g hg
  have he (x : Plane) : U ((-streamVelocity ψ) x) i = -Dx i ψ x := by
    fin_cases i <;> simp [U, streamVelocity]
  simp_rw [he, neg_mul, integral_neg, Dirichlet.parts_mul hψ hg, neg_neg]

private theorem stream_dilate (ψ : Scalar) (hR : 0 < R) :
    streamVelocity (fun x => ψ (R • x)) = R • (fun x => streamVelocity ψ (R • x)) := by
  funext x
  ext i
  fin_cases i <;> simp [streamVelocity, SpatialScale.derivative_dilate ψ hR]

/-- Subtracting a constant leaves the velocity unchanged. The L² cost of
the centered stream divided by the radius is controlled on the same shell. -/
theorem center_bound :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ ψ : Scalar, ContDiff ℝ ∞ ψ →
      MemLp (streamVelocity ψ) 2 volume → ∀ R : ℝ, 0 < R →
      ∃ q : Scalar, ContDiff ℝ ∞ q ∧ streamVelocity q = streamVelocity ψ ∧
        eLpNorm (R⁻¹ • q) 2 (dx (shell R)) ≤ A * eLpNorm (streamVelocity ψ) 2 (dx (shell R)) := by
  obtain ⟨A,hA,h⟩ := StreamAnnular.annularBound StreamParts.divParts 2 (by norm_num) (by finiteness)
  refine ⟨A,hA,fun ψ hψ hv R hR => ?_⟩
  let φ : Scalar := R⁻¹ • (fun x => ψ (R • x))
  have hφ : ContDiff ℝ ∞ φ := (hψ.comp (contDiff_id.const_smul R)).const_smul R⁻¹
  have he : streamVelocity φ = fun x => streamVelocity ψ (R • x) := by
    have hd : ContDiff ℝ ∞ (fun x => ψ (R • x)) := hψ.comp (contDiff_id.const_smul R)
    have hh : streamVelocity φ = R⁻¹ • streamVelocity (fun x => ψ (R • x)) := by
      funext x
      ext i
      fin_cases i <;> simp [φ, streamVelocity, Dx_scale hd]
    rw [hh, stream_dilate ψ hR, inv_smul_smul₀ hR.ne']
  have hm : MemLp (streamVelocity φ) 2 (dx annulus) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), he, pullback_norm hR]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hv.restrict _).eLpNorm_lt_top
  have hb := h _ ((smooth_streamVelocity hφ).continuous.neg.locallyIntegrable) hm.neg
    φ hφ.continuous.locallyIntegrable (weak_stream hφ)
  let c := ⨍ x, φ x ∂dx annulus
  let q : Scalar := fun x => ψ x - R * c
  refine ⟨q,hψ.sub contDiff_const,?_,?_⟩
  · funext x
    ext i
    fin_cases i <;> simp [q, streamVelocity, Dx, fderiv_sub_const]
  · have hn : StreamBuild.normalize φ = fun x => (R⁻¹ • q) (R • x) := by
      funext x
      change R⁻¹ * ψ (R • x) - c = R⁻¹ * (ψ (R • x) - R * c)
      rw [mul_sub, inv_mul_cancel_left₀ hR.ne']
    rw [eLpNorm_neg, he, hn, pullback_norm hR, pullback_norm hR, mul_left_comm A] at hb
    exact (ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mp hb

/-- Bounds for the radial cutoff. For radii at least one, the second
derivative also satisfies the weaker first-order bound used below. -/
structure Cut (χ : Scalar) (R B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  support : HasCompactSupport χ
  one : ∀ x ∈ disk R, χ x = 1
  deviation : ∀ x, ‖χ x - 1‖ ≤ 1
  flat : ∀ x ∉ shell R, ∃ c, χ =ᶠ[𝓝 x] fun _ => c
  first : ∀ x, ‖streamVelocity χ x‖ ≤ R⁻¹ * B
  second : ∀ i x, ‖Dx i (streamVelocity χ) x‖ ≤ R⁻¹ * B

private theorem dilated_deriv (hχ : ContDiff ℝ ∞ χ) (hR : 0 < R) (i : Fin 2) (x : Plane) :
    Dx i (streamVelocity (fun y => χ (R • y))) x =
      R • R • Dx i (streamVelocity χ) (R • x) := by
  have hd : ContDiff ℝ ∞ (fun y => streamVelocity χ (R • y)) :=
    (smooth_streamVelocity hχ).comp (contDiff_id.const_smul R)
  rw [stream_dilate χ hR, ← SpatialScale.derivative_dilate (streamVelocity χ) hR]
  simp [Dx, fderiv_const_smul (hd.differentiable (by simp) x)]

theorem exists_cut : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∃ χ, Cut χ R B := by
  obtain ⟨ζ,hζ⟩ := exists_mask
  let ρ : Scalar := fun x => 1 - ζ x
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub hζ.smooth
  have hc : HasCompactSupport ρ := by
    apply HasCompactSupport.intro (isCompact_closedDisk (11/8))
    intro x hx
    exact sub_eq_zero.mpr (hζ.outer x (le_of_not_ge hx)).symm
  have hw := smoothTest_streamVelocity (Ω := univ) (ψ := ρ) ⟨hρ,hc,subset_univ _⟩
  obtain ⟨A,hA⟩ := hw.2.1.exists_bound_of_continuous hw.1.continuous
  obtain ⟨D,hD⟩ := (hw.2.1.fderiv ℝ).exists_bound_of_continuous
    (hw.1.continuous_fderiv (by simp))
  let B := max A D
  have hB : 0 ≤ B := (norm_nonneg _).trans ((hA 0).trans (le_max_left _ _))
  refine ⟨B,hB,fun R hR => ?_⟩
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hi : 0 < R⁻¹ := by positivity
  let χ : Scalar := fun x => ρ (R⁻¹ • x)
  have hχ : HasCompactSupport χ := hc.comp_homeomorph (Homeomorph.smulOfNeZero _ hi.ne')
  refine ⟨χ,hρ.comp (contDiff_id.const_smul R⁻¹),hχ,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hx' : radius (R⁻¹ • x) < 1 := by
      rw [radius_smul hi.le, inv_mul_lt_iff₀ hr, mul_one]
      exact hx
    simp [χ, ρ, hζ.inner _ (hx'.le.trans (by norm_num : (1:ℝ) ≤ 9/8))]
  · intro x
    have hv := hζ.range (R⁻¹ • x)
    simpa [χ, ρ, Real.norm_of_nonneg hv.1] using hv.2
  · intro x hx
    obtain ⟨c,hc'⟩ := hζ.const_off (y := R⁻¹ • x) (fun hy => hx (band_subset hy))
    refine ⟨1-c, ?_⟩
    have ht : Tendsto (fun y : Plane => R⁻¹ • y) (𝓝 x) (𝓝 (R⁻¹ • x)) :=
      (show Continuous (fun y : Plane => R⁻¹ • y) by fun_prop).tendsto x
    filter_upwards [ht.eventually hc'] with y hy
    exact congrArg (fun z => 1 - z) hy
  · intro x
    unfold χ
    rw [stream_dilate ρ hi, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hi.le]
    exact mul_le_mul_of_nonneg_left ((hA _).trans (le_max_left _ _)) hi.le
  · intro i x
    have haxis : ‖axis i‖ = 1 := by fin_cases i <;> simp [axis, Prod.norm_def]
    have hd : ‖Dx i (streamVelocity ρ) (R⁻¹ • x)‖ ≤ B :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [haxis, mul_one]
        exact (hD _).trans (le_max_right _ _))
    unfold χ
    rw [dilated_deriv hρ hi, norm_smul, norm_smul, Real.norm_of_nonneg hi.le]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)).trans hd) hi.le

variable {B : ℝ} {C : Set Plane} {x : Plane}

theorem Cut.stream_zero (hc : Cut χ R B) (hx : x ∉ shell R) :
    streamVelocity χ =ᶠ[𝓝 x] fun _ => 0 := by
  obtain ⟨c,he⟩ := hc.flat x hx
  filter_upwards [he.eventuallyEq_nhds] with z hz
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, hz.fderiv_eq]

theorem Cut.agree (hc : Cut χ R B) (ψ : Scalar) (hx : x ∈ disk R) :
    streamVelocity (χ * ψ) =ᶠ[𝓝 x] streamVelocity ψ := by
  have he : χ * ψ =ᶠ[𝓝 x] ψ := by
    filter_upwards [(isOpen_lt continuous_radius continuous_const).mem_nhds hx] with z hz
    simp [hc.one z hz]
  filter_upwards [he.eventuallyEq_nhds] with z hz
  simp only [streamVelocity, Dx, hz.fderiv_eq]

theorem Cut.valid (hc : Cut χ R B) (hψ : ContDiff ℝ ∞ ψ) (hs : C ⊆ disk R)
    (hd : Disjoint (tsupport (streamVelocity ψ)) C) :
    SmoothTest Cᶜ (streamVelocity (χ * ψ)) ∧ ∀ y, divV (streamVelocity (χ * ψ)) y = 0 := by
  have ht := smoothTest_streamVelocity (Ω := univ) (ψ := χ * ψ)
    ⟨hc.smooth.mul hψ, hc.support.mul_right, subset_univ _⟩
  refine ⟨⟨ht.1,ht.2.1,?_⟩,divV_streamVelocity (hc.smooth.mul hψ)⟩
  intro x hx hxC
  have hn : x ∉ tsupport (streamVelocity ψ) := fun h => disjoint_left.mp hd h hxC
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    ((hc.agree ψ (hs hxC)).trans (notMem_tsupport_iff_eventuallyEq.mp hn))) hx

private theorem grad_expansion (hc : Cut χ R B) (hψ : ContDiff ℝ ∞ ψ)
    (he : streamVelocity ψ = v) (i : Fin 2) (x : Plane) :
    grad (streamVelocity (χ * ψ)) x i - grad v x i =
      ((χ x - 1) • Dx i v x + Dx i χ x • v x) +
      (ψ x • Dx i (streamVelocity χ) x + Dx i ψ x • streamVelocity χ x) := by
  have hv : ContDiff ℝ ∞ v := he ▸ smooth_streamVelocity hψ
  have hd := smooth_streamVelocity hc.smooth
  have ha : Dx i (χ • v + ψ • streamVelocity χ) x =
      Dx i (χ • v) x + Dx i (ψ • streamVelocity χ) x := by
    rw [Dx, fderiv_add ((hc.smooth.smul hv).differentiable (by simp) x)
      ((hψ.smul hd).differentiable (by simp) x)]
    rfl
  rw [Dirichlet.stream_mul hc.smooth hψ, he]
  simp only [grad, ha, Dirichlet.Dx_smul hc.smooth hv, Dirichlet.Dx_smul hψ hd,
    sub_smul, one_smul]
  abel

private theorem shell_term (hr : 0 < R) (hB : 0 ≤ B) (ψ : Scalar) {z : Vec}
    (hb : ‖z‖ ≤ R⁻¹ * B) (hz : x ∉ shell R → z = 0) :
    ‖ψ x • z‖ ≤ B * ‖(shell R).indicator (R⁻¹ • ψ) x‖ := by
  by_cases hx : x ∈ shell R
  · rw [indicator_of_mem hx, Pi.smul_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring)
  · rw [hz hx, smul_zero, norm_zero]
    positivity

/-- Fixed L² majorant for the terms involving the velocity and its derivative.
The term with the undifferentiated stream is estimated separately on the shell. -/
def envelope (v : Field) (B : ℝ) : Scalar :=
  fun x => ‖grad v x‖ + (1 + 2 * B) * ‖v x‖

private theorem Cut.pointwise (hc : Cut χ R B) (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hψ : ContDiff ℝ ∞ ψ) (he : streamVelocity ψ = v) (x : Plane) :
    let M := ‖(disk R)ᶜ.indicator (envelope v B) x‖ +
      B * ‖(shell R).indicator (R⁻¹ • ψ) x‖
    ‖streamVelocity (χ * ψ) x - v x‖ ≤ M ∧
      ‖grad (streamVelocity (χ * ψ)) x - grad v x‖ ≤ M := by
  dsimp only
  have hr := zero_lt_one.trans_le hR
  by_cases hx : x ∈ disk R
  · have hv : streamVelocity (χ * ψ) =ᶠ[𝓝 x] v := he ▸ hc.agree ψ hx
    have hd : grad (streamVelocity (χ * ψ)) x = grad v x := by
      funext i
      change fderiv ℝ (streamVelocity (χ * ψ)) x (axis i) = fderiv ℝ v x (axis i)
      rw [hv.fderiv_eq]
    rw [hv.eq_of_nhds, hd, sub_self, sub_self, norm_zero, norm_zero]
    constructor <;> positivity
  rw [indicator_of_mem (mem_compl hx), envelope, Real.norm_of_nonneg (by positivity)]
  have hs : ‖streamVelocity χ x‖ ≤ B :=
    (hc.first x).trans (mul_le_of_le_one_left hB (inv_le_one_of_one_le₀ hR))
  have ht (w : Vec) : ‖(χ x - 1) • w‖ ≤ ‖w‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc.deviation x)
  constructor
  · rw [Dirichlet.stream_mul hc.smooth hψ, he, Pi.add_apply, Pi.smul_apply',
      Pi.smul_apply', add_sub_right_comm,
      show χ x • v x - v x = (χ x - 1) • v x by rw [sub_smul, one_smul]]
    refine (norm_add_le _ _).trans (add_le_add ((ht _).trans ?_)
      (shell_term hr hB ψ (hc.first x) (fun h => (hc.stream_zero h).eq_of_nhds)))
    linarith only [norm_nonneg (grad v x), mul_nonneg hB (norm_nonneg (v x))]
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.sub_apply, grad_expansion hc hψ he]
    have h₁ : ‖Dx i χ x • v x‖ ≤ B * ‖v x‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((Dirichlet.partial_le χ i x).trans hs) (norm_nonneg _)
    have h₂ : ‖Dx i ψ x • streamVelocity χ x‖ ≤ ‖v x‖ * B := by
      rw [norm_smul]
      exact mul_le_mul (he ▸ Dirichlet.partial_le ψ i x) hs (norm_nonneg _) (norm_nonneg _)
    have h₃ := shell_term (x := x) hr hB ψ (hc.second i x)
      (fun h => by simp [Dx, (hc.stream_zero h).fderiv_eq])
    have h₀ : ‖(χ x - 1) • Dx i v x‖ ≤ ‖grad v x‖ :=
      (ht _).trans (norm_le_pi_norm (grad v x) i)
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add h₀ h₁))
      ((norm_add_le _ _).trans (add_le_add h₃ h₂))).trans ?_)
    linarith only [norm_nonneg (v x)]

private theorem cont_grad (hv : ContDiff ℝ ∞ v) : Continuous (grad v) :=
  continuous_pi fun i => (smooth_Dx hv i).continuous

private theorem disk_meas (R : ℝ) : MeasurableSet (disk R) :=
  (isOpen_lt continuous_radius continuous_const).measurableSet

/-- The same L² tail estimate works for both errors. -/
theorem Cut.error_le {A : ℝ≥0∞} (hc : Cut χ R B) (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hψ : ContDiff ℝ ∞ ψ) (he : streamVelocity ψ = v)
    (hp : eLpNorm (R⁻¹ • ψ) 2 (dx (shell R)) ≤ A * eLpNorm v 2 (dx (shell R))) :
    let u := streamVelocity (χ * ψ)
    let M := eLpNorm (envelope v B) 2 (dx (disk R)ᶜ) +
      ‖B‖ₑ * (A * eLpNorm v 2 (dx (disk R)ᶜ))
    eLpNorm (u - v) 2 volume ≤ M ∧ eLpNorm (grad u - grad v) 2 volume ≤ M := by
  let f := (disk R)ᶜ.indicator (envelope v B)
  let g := (shell R).indicator (R⁻¹ • ψ)
  let F : Scalar := fun x => ‖f x‖
  let G : Scalar := fun x => ‖g x‖
  have hu := smooth_streamVelocity (hc.smooth.mul hψ)
  have hv : ContDiff ℝ ∞ v := he ▸ smooth_streamVelocity hψ
  have hf : AEStronglyMeasurable f volume :=
    ((cont_grad hv).norm.add (continuous_const.mul hv.continuous.norm)).aestronglyMeasurable.indicator
      (disk_meas R).compl
  have hg : AEStronglyMeasurable g volume :=
    (hψ.continuous.const_smul R⁻¹).aestronglyMeasurable.indicator (measurable_shell R)
  have hbound : eLpNorm (F + B • G) 2 volume ≤
      eLpNorm (envelope v B) 2 (dx (disk R)ᶜ) + ‖B‖ₑ * (A * eLpNorm v 2 (dx (disk R)ᶜ)) := by
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    unfold F G
    rw [eLpNorm_const_smul, eLpNorm_norm _ hf, eLpNorm_norm _ hg]
    unfold f g
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (disk_meas R).compl.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict (measurable_shell R).nullMeasurableSet]
    exact add_le_add le_rfl (mul_le_mul_right (hp.trans (mul_le_mul_right
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (shell_subset
        (zero_lt_one.trans_le hR)))) _)) _)
  exact ⟨(eLpNorm_mono_ae_real (hu.continuous.sub hv.continuous).aestronglyMeasurable
    (g := F + B • G) (ae_of_all _ fun x => (hc.pointwise hR hB hψ he x).1)).trans hbound,
    (eLpNorm_mono_ae_real ((cont_grad hu).sub (cont_grad hv)).aestronglyMeasurable
      (g := F + B • G) (ae_of_all _ fun x => (hc.pointwise hR hB hψ he x).2)).trans hbound⟩

private theorem tail_limit {E : Type} [NormedAddCommGroup E] {f : Plane → E}
    (hf : MemLp f 2 volume) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => eLpNorm f 2 (dx (disk (r n))ᶜ)) atTop (𝓝 0) := by
  let F (n : ℕ) := (disk (r n))ᶜ.indicator f
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    hf.aestronglyMeasurable.indicator (disk_meas _).compl
  let p := (2 : ℝ≥0∞).toReal
  have hp : 0 < p := by norm_num [p]
  have ht : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ^ p) atTop
      (𝓝 (∫⁻ _ : Plane, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖f x‖ₑ ^ p)
      (fun n => (hm n).eNorm.pow_const _) ?_
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by finiteness)
        hf.eLpNorm_lt_top).ne ?_
    · intro n
      refine ae_of_all _ fun x => ENNReal.rpow_le_rpow ?_ hp.le
      by_cases hx : x ∈ (disk (r n))ᶜ <;> simp [F, hx]
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [hr.eventually (eventually_gt_atTop (radius x))] with n hn
      have hx : x ∉ (disk (r n))ᶜ := not_not.mpr hn
      simp [F, hx, ENNReal.zero_rpow_of_pos hp]
  rw [lintegral_zero] at ht
  have hl := ht.ennrpow_const (1 / p)
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] at hl
  refine hl.congr fun n => ?_
  rw [dx, ← eLpNorm_indicator_eq_eLpNorm_restrict (disk_meas _).compl.nullMeasurableSet]
  exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by finiteness) (hm n)).symm

/-- Smooth solenoidal H¹ fields supported away from a compact set have
compactly supported solenoidal approximants in the same open region. -/
theorem compact {C : Set Plane} (hk : IsCompact C) {v : Field} (hc : ContDiff ℝ ∞ v)
    (hs : ∀ y, divV v y = 0) (hd : Disjoint (tsupport v) C)
    (hv : MemLp v 2 volume) (hD : MemLp (grad v) 2 volume) :
    ∃ u : ℕ → Field, (∀ n, SmoothTest Cᶜ (u n) ∧ ∀ y, divV (u n) y = 0) ∧
      Tendsto (fun n => eLpNorm (u n - v) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (grad (u n) - grad v) 2 volume) atTop (𝓝 0) := by
  obtain ⟨D,hcD⟩ := hk.exists_bound_of_continuousOn continuous_radius.continuousOn
  let r (n : ℕ) : ℝ := n + (|D| + 1)
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hr₁ (n : ℕ) : 1 ≤ r n := by
    unfold r
    linarith [abs_nonneg D, Nat.cast_nonneg (α := ℝ) n]
  have hrC (n : ℕ) : C ⊆ disk (r n) := by
    intro x hx
    change radius x < (n : ℝ) + (|D| + 1)
    have h := (le_abs_self (radius x)).trans (hcD x hx)
    linarith [le_abs_self D, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨ψ,hψ,_,he⟩ := Cutoff.exists_stream hc hs
  subst v
  obtain ⟨A,hA,hcenter⟩ := center_bound
  choose q hq hqv hqb using fun n =>
    hcenter ψ hψ hv (r n) (zero_lt_one.trans_le (hr₁ n))
  obtain ⟨B,hB,hcut⟩ := exists_cut
  choose χ hχ using fun n => hcut (r n) (hr₁ n)
  let u (n : ℕ) := streamVelocity (χ n * q n)
  refine ⟨u, fun n => (hχ n).valid (hq n) (hrC n) (by rw [hqv n]; exact hd), ?_⟩
  have hm : MemLp (envelope (streamVelocity ψ) B) 2 volume :=
    hD.norm.add (hv.norm.const_smul (1 + 2 * B))
  have hl := (tail_limit hm hr).add (ENNReal.Tendsto.const_mul (a := ‖B‖ₑ)
    (ENNReal.Tendsto.const_mul (tail_limit hv hr) (Or.inr hA.ne)) (Or.inr (by finiteness)))
  rw [mul_zero, mul_zero, add_zero] at hl
  have herr (n : ℕ) := (hχ n).error_le (hr₁ n) hB (hq n) (hqv n) (hqb n)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) (fun n => (herr n).1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) (fun n => (herr n).2)⟩

theorem Cut.velocity_le {A : ℝ≥0∞} (hc : Cut χ R B) (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hψ : ContDiff ℝ ∞ ψ) (he : streamVelocity ψ = v)
    (hp : eLpNorm (R⁻¹ • ψ) 2 (dx (shell R)) ≤ A * eLpNorm v 2 (dx (shell R))) :
    let u := streamVelocity (χ * ψ)
    let M := eLpNorm v 2 (dx (disk R)ᶜ) +
      ‖B‖ₑ * (A * eLpNorm v 2 (dx (disk R)ᶜ))
    eLpNorm (u - v) 2 volume ≤ M := by
  let f := (disk R)ᶜ.indicator v
  let g := (shell R).indicator (R⁻¹ • ψ)
  let F : Scalar := fun x => ‖f x‖
  let G : Scalar := fun x => ‖g x‖
  have hu := smooth_streamVelocity (hc.smooth.mul hψ)
  have hv : ContDiff ℝ ∞ v := he ▸ smooth_streamVelocity hψ
  have hf : AEStronglyMeasurable f volume :=
    hv.continuous.aestronglyMeasurable.indicator
      (disk_meas R).compl
  have hg : AEStronglyMeasurable g volume :=
    (hψ.continuous.const_smul R⁻¹).aestronglyMeasurable.indicator (measurable_shell R)
  have hbound : eLpNorm (F + B • G) 2 volume ≤
      eLpNorm v 2 (dx (disk R)ᶜ) + ‖B‖ₑ * (A * eLpNorm v 2 (dx (disk R)ᶜ)) := by
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    unfold F G
    rw [eLpNorm_const_smul, eLpNorm_norm _ hf, eLpNorm_norm _ hg]
    unfold f g
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (disk_meas R).compl.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict (measurable_shell R).nullMeasurableSet]
    exact add_le_add le_rfl (mul_le_mul_right (hp.trans (mul_le_mul_right
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (shell_subset
        (zero_lt_one.trans_le hR)))) _)) _)
  refine (eLpNorm_mono_ae_real (hu.continuous.sub hv.continuous).aestronglyMeasurable
    (g := F + B • G) (ae_of_all _ fun x => ?_)).trans hbound
  change ‖streamVelocity (χ * ψ) x - v x‖ ≤ ‖f x‖ + B * ‖g x‖
  by_cases hx : x ∈ disk R
  · rw [(hc.agree ψ hx).eq_of_nhds, he, sub_self, norm_zero]
    positivity
  unfold f g
  rw [indicator_of_mem (mem_compl hx),Dirichlet.stream_mul hc.smooth hψ, he,
    Pi.add_apply, Pi.smul_apply', Pi.smul_apply', add_sub_right_comm,
    show χ x • v x - v x = (χ x - 1) • v x by rw [sub_smul,one_smul]]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc.deviation x))
    (shell_term (zero_lt_one.trans_le hR) hB ψ (hc.first x)
      (fun h => (hc.stream_zero h).eq_of_nhds)))

theorem compact_two {C : Set Plane} (hk : IsCompact C) {v : Field} (hc : ContDiff ℝ ∞ v)
    (hs : ∀ y, divV v y = 0) (hd : Disjoint (tsupport v) C)
    (hv : MemLp v 2 volume) :
    ∃ u : ℕ → Field, (∀ n, SmoothTest Cᶜ (u n) ∧ ∀ y, divV (u n) y = 0) ∧
      Tendsto (fun n => eLpNorm (u n - v) 2 volume) atTop (𝓝 0) := by
  obtain ⟨D,hcD⟩ := hk.exists_bound_of_continuousOn continuous_radius.continuousOn
  let r (n : ℕ) : ℝ := n + (|D| + 1)
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hr₁ (n : ℕ) : 1 ≤ r n := by
    unfold r
    linarith [abs_nonneg D, Nat.cast_nonneg (α := ℝ) n]
  have hrC (n : ℕ) : C ⊆ disk (r n) := by
    intro x hx
    change radius x < (n : ℝ) + (|D| + 1)
    have h := (le_abs_self (radius x)).trans (hcD x hx)
    linarith [le_abs_self D, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨ψ,hψ,_,he⟩ := Cutoff.exists_stream hc hs
  subst v
  obtain ⟨A,hA,hcenter⟩ := center_bound
  choose q hq hqv hqb using fun n =>
    hcenter ψ hψ hv (r n) (zero_lt_one.trans_le (hr₁ n))
  obtain ⟨B,hB,hcut⟩ := exists_cut
  choose χ hχ using fun n => hcut (r n) (hr₁ n)
  let u (n : ℕ) := streamVelocity (χ n * q n)
  refine ⟨u, fun n => (hχ n).valid (hq n) (hrC n) (by rw [hqv n]; exact hd), ?_⟩
  have hl := (tail_limit hv hr).add (ENNReal.Tendsto.const_mul (a := ‖B‖ₑ)
    (ENNReal.Tendsto.const_mul (tail_limit hv hr) (Or.inr hA.ne)) (Or.inr (by finiteness)))
  rw [mul_zero,mul_zero,add_zero] at hl
  exact tendsto_const_nhds.squeeze hl (fun _ => zero_le) fun n =>
    (hχ n).velocity_le (hr₁ n) hB (hq n) (hqv n) (hqb n)

end Finn.GraphInfinity
