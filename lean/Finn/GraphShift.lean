-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.DirichletError
public import Finn.Minkowski

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.GraphShift

open Finn.Geometry

/-! Local shifts of a stream function in the velocity graph norm. The stream
itself need not be in L². Only its increments enter the cutoff terms. -/

def pushed (χ ψ : Plane → ℝ) (z : Plane) : Plane → ℝ :=
  fun y => ψ y + χ y * (ψ (y+z) - ψ y)

variable {E : Type} [NormedAddCommGroup E]

private def inc (f : Plane → E) (z : Plane) : Plane → E := fun y => f (y+z) - f y

private def Vanishes (u : ℕ → Plane → E) : Prop :=
  Tendsto (fun n => eLpNorm (u n) 2 volume) atTop (𝓝 0)

private theorem Vanishes.add {u w : ℕ → Plane → E} (hu : Vanishes u) (hw : Vanishes w) :
    Vanishes (fun n => u n + w n) := by
  unfold Vanishes at *
  have ht := hu.add hw
  rw [add_zero] at ht
  exact tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun _ => eLpNorm_add_le one_le_two

private theorem Vanishes.smul_left [NormedSpace ℝ E] {u : ℕ → Plane → E}
    (hu : Vanishes u) {χ : Plane → ℝ} (hχ : SmoothTest univ χ) :
    Vanishes (fun n => χ • u n) := by
  have hm : MemLp χ ⊤ volume := hχ.1.continuous.memLp_of_hasCompactSupport hχ.2.1
  have ht := ENNReal.Tendsto.const_mul hu (Or.inr hm.eLpNorm_ne_top)
  rw [mul_zero] at ht
  exact tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun _ =>
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 (by norm_num)

private theorem Vanishes.smul_right [NormedSpace ℝ E] {φ : ℕ → Plane → ℝ}
    (hφ : Vanishes φ) {u : Plane → E} (hu : SmoothTest univ u) :
    Vanishes (fun n => φ n • u) := by
  have hm : MemLp u ⊤ volume := hu.1.continuous.memLp_of_hasCompactSupport hu.2.1
  have ht := ENNReal.Tendsto.mul_const hφ (Or.inr hm.eLpNorm_ne_top)
  rw [zero_mul] at ht
  exact tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun _ =>
    eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos 2 (by norm_num)

/-- Translations are continuous on L², including for the tensor field. -/
private theorem fixed_inc {f : Plane → E} (hf : MemLp f 2 volume)
    {z : ℕ → Plane} (hz : Tendsto z atTop (𝓝 0)) :
    Vanishes (fun n => inc f (z n)) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  have hc : Continuous (fun b : Plane => DomAddAct.mk b +ᵥ hf.toLp f) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have ht := ((hc.tendsto 0).comp hz).edist (tendsto_const_nhds (x := hf.toLp f))
  simp only [Function.comp_def, DomAddAct.mk_zero, zero_vadd, edist_self] at ht
  refine ht.congr fun n => ?_
  rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
  congr 1
  funext y
  change f (z n + y) - f y = f (y + z n) - f y
  rw [add_comm]

/-- A convergent sequence can be translated by a sequence of small vectors.
Only eventual finiteness of the error norms is used. -/
private theorem moving_inc {u : ℕ → Plane → E} {f : Plane → E} (hf : MemLp f 2 volume)
    (h : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0))
    {z : ℕ → Plane} (hz : Tendsto z atTop (𝓝 0)) :
    Vanishes (fun n => inc (u n) (z n)) := by
  have ht := (h.add h).add (fixed_inc hf hz)
  rw [add_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn
  have hm := aestronglyMeasurable_of_eLpNorm_lt_top hn
  have he : inc (u n) (z n) = inc (u n - f) (z n) + inc f (z n) := by
    funext y
    simp only [inc, Pi.sub_apply, Pi.add_apply]
    abel
  rw [he]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
  change eLpNorm ((u n - f) ∘ (fun y => y + z n) - (u n - f)) 2 volume ≤ _
  exact (eLpNorm_sub_le one_le_two).trans_eq
    (congrArg (· + eLpNorm (u n - f) 2 volume)
      (eLpNorm_comp_measurePreserving hm (measurePreserving_add_right volume (z n))))

private theorem segment {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z x : Plane) :
    inc ψ z x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ ψ (x + t • z) z := by
  let γ (t : ℝ) := x + t • z
  have hd (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (ψ ∘ γ) (fderiv ℝ ψ (γ t) z) t := by
    have h : HasDerivAt γ z t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const z).const_add x
    exact (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h
  have hc : Continuous (fun t => fderiv ℝ ψ (γ t) z) :=
    ((hψ.continuous_fderiv (by simp)).comp (show Continuous γ by unfold γ; fun_prop)).clm_apply
      continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  simpa [inc, γ] using he.symm

private theorem two {f : Plane → ℝ} (hf : Continuous f) :
    eLpNorm f 2 volume = (∫⁻ y, ‖f y‖ₑ ^ 2) ^ (1/2 : ℝ) := by
  simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hf.aestronglyMeasurable

/-- Integrate the directional derivative along the segment. Minkowski and
translation invariance bound this increment independently of the stream's constant. -/
private theorem stream_bound {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : Plane) :
    eLpNorm (inc ψ z) 2 volume ≤
      ENNReal.ofReal (2 * ‖z‖) * eLpNorm (streamVelocity ψ) 2 volume := by
  let d (x : Plane) := fderiv ℝ ψ x z
  have hd : Continuous d := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  refine le_trans (b := eLpNorm d 2 volume) ?_ (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    hd.aestronglyMeasurable (ae_of_all _ fun x => Dirichlet.ray_slope ψ x z) 2)
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let F := fun (t : ℝ) (x : Plane) => ‖d (x + t • z)‖ₑ
  have hF : Measurable (Function.uncurry F) :=
    (hd.comp (show Continuous (fun p : ℝ × Plane => p.2 + p.1 • z) by fun_prop)).measurable.eNorm
  have hc : Continuous (inc ψ z) :=
    (hψ.continuous.comp (continuous_id.add_const z)).sub hψ.continuous
  rw [two hc]
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x =>
    pow_le_pow_left (b := ∫⁻ t, F t x ∂μ) ?_ 2) (by norm_num))
    ((Minkowski.integral_le μ volume F hF).trans_eq ?_)
  · rw [segment hψ]
    exact eNorm_integral_le_lintegral_eNorm _
  · have he (t : ℝ) : (∫⁻ x, F t x ^ 2) ^ (1/2 : ℝ) = eLpNorm d 2 volume := by
      have ht := hd.comp (continuous_id.add_const (t • z))
      exact (two ht).symm.trans (eLpNorm_comp_measurePreserving hd.aestronglyMeasurable
        (measurePreserving_add_right volume (t • z)))
    rw [lintegral_congr he]
    simp [μ, Real.volume_Ioc]

private theorem small_stream_inc {ψ : ℕ → Plane → ℝ} (hψ : ∀ n, ContDiff ℝ ∞ (ψ n))
    {v : Field} (hv : MemLp v 2 volume)
    (h : Tendsto (fun n => eLpNorm (streamVelocity (ψ n) - v) 2 volume) atTop (𝓝 0))
    {z : ℕ → Plane} (hz : Tendsto z atTop (𝓝 0)) :
    Vanishes (fun n => inc (ψ n) (z n)) := by
  have hz' := ENNReal.tendsto_ofReal (hz.norm.const_mul 2)
  simp only [norm_zero, mul_zero, ENNReal.ofReal_zero] at hz'
  have hm := h.add (tendsto_const_nhds (x := eLpNorm v 2 volume))
  rw [zero_add] at hm
  have ht := ENNReal.Tendsto.mul hz' (Or.inr hv.eLpNorm_ne_top) hm (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at ht
  refine tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun n => ?_
  have he := eLpNorm_add_le (μ := volume) (f := streamVelocity (ψ n) - v) (g := v)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [sub_add_cancel] at he
  exact (stream_bound (hψ n) (z n)).trans (mul_le_mul_right he _)

private theorem smooth_inc [NormedSpace ℝ E] {f : Plane → E}
    (hf : ContDiff ℝ ∞ f) (z : Plane) : ContDiff ℝ ∞ (inc f z) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub hf

private theorem Dx_inc [NormedSpace ℝ E] {f : Plane → E}
    (hf : ContDiff ℝ ∞ f) (z : Plane) (i : Fin 2) : Dx i (inc f z) = inc (Dx i f) z := by
  have hs : ContDiff ℝ ∞ (fun y => f (y+z)) := hf.comp (contDiff_id.add contDiff_const)
  funext y
  change fderiv ℝ ((fun y => f (y + z)) - f) y (axis i) = _
  rw [fderiv_sub (hs.differentiable (by simp) y) (hf.differentiable (by simp) y),
    fderiv_comp_add_right]
  rfl

private theorem stream_inc {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : Plane) :
    streamVelocity (inc ψ z) = inc (streamVelocity ψ) z := by
  funext y
  change (!₂[Dx 1 (inc ψ z) y, -Dx 0 (inc ψ z) y] : Vec) = _
  rw [Dx_inc hψ, Dx_inc hψ]
  ext i
  fin_cases i <;> simp [streamVelocity, inc]
  ring

private theorem grad_inc {u : Field} (hu : ContDiff ℝ ∞ u) (z : Plane) :
    grad (inc u z) = inc (grad u) z := by
  funext y i
  rw [grad, Dx_inc hu]
  rfl

private theorem stream_add {ψ φ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) :
    streamVelocity (ψ + φ) = streamVelocity ψ + streamVelocity φ := by
  funext y
  ext i
  fin_cases i <;> simp [streamVelocity, Vorticity.Dx_add hψ hφ]
  ring

private theorem grad_add {u w : Field} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    grad (u + w) = grad u + grad w := by
  funext y i
  rw [grad, Dx, fderiv_add (hu.differentiable (by simp) y) (hw.differentiable (by simp) y)]
  rfl

private theorem grad_of_partials {u : ℕ → Field}
    (h : ∀ i, Vanishes (fun n => Dx i (u n))) : Vanishes (fun n => grad (u n)) := by
  unfold Vanishes at *
  have ht := (h 0).add (h 1)
  rw [add_zero] at ht
  refine tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun n => ?_
  have hm (i) : Measurable (Dx i (u n)) := measurable_fderiv_apply_const ℝ (u n) (axis i)
  have hG : Measurable (grad (u n)) := Measurable.of_eval hm
  rw [← eLpNorm_norm _ (hm 0).aestronglyMeasurable,
    ← eLpNorm_norm _ (hm 1).aestronglyMeasurable]
  refine le_trans (eLpNorm_mono hG.aestronglyMeasurable ?_) (eLpNorm_add_le one_le_two)
  intro y
  rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  fin_cases i
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

/-- The two velocity terms give four terms in each derivative. Each is an
L² error multiplied by a fixed bounded derivative of the cutoff of order 0, 1 or 2. -/
private theorem cutoff {χ : Plane → ℝ} (hχ : SmoothTest univ χ)
    {φ : ℕ → Plane → ℝ} (hφ : ∀ n, ContDiff ℝ ∞ (φ n)) (h0 : Vanishes φ)
    (h1 : Vanishes (fun n => streamVelocity (φ n)))
    (h2 : Vanishes (fun n => grad (streamVelocity (φ n)))) :
    Vanishes (fun n => streamVelocity (χ * φ n)) ∧
      Vanishes (fun n => grad (streamVelocity (χ * φ n))) := by
  have hrot := smoothTest_streamVelocity hχ
  have hmul (n) := Dirichlet.stream_mul hχ.1 (hφ n)
  simp_rw [hmul]
  refine ⟨(h1.smul_left hχ).add (h0.smul_right hrot), grad_of_partials fun i => ?_⟩
  have hd : Vanishes (fun n => Dx i (φ n)) := by
    refine tendsto_const_nhds.squeeze h1 (fun _ => zero_le) fun n => ?_
    exact eLpNorm_mono (Vorticity.smooth_Dx (hφ n) i).continuous.aestronglyMeasurable
      (Dirichlet.partial_le (φ n) i)
  have hu : Vanishes (fun n => Dx i (streamVelocity (φ n))) := by
    refine tendsto_const_nhds.squeeze h2 (fun _ => zero_le) fun n => ?_
    exact eLpNorm_mono
      (Vorticity.smooth_Dx (smooth_streamVelocity (hφ n)) i).continuous.aestronglyMeasurable
      (fun y => norm_le_pi_norm (grad (streamVelocity (φ n)) y) i)
  have he (n) : Dx i (χ • streamVelocity (φ n) + φ n • streamVelocity χ) =
      (χ • Dx i (streamVelocity (φ n)) + Dx i χ • streamVelocity (φ n)) +
      (φ n • Dx i (streamVelocity χ) + Dx i (φ n) • streamVelocity χ) := by
    have hv := smooth_streamVelocity (hφ n)
    funext y
    change grad (χ • streamVelocity (φ n) + φ n • streamVelocity χ) y i = _
    rw [grad_add (hχ.1.smul hv) ((hφ n).smul hrot.1)]
    change Dx i (χ • streamVelocity (φ n)) y + Dx i (φ n • streamVelocity χ) y = _
    rw [Dirichlet.Dx_smul hχ.1 hv, Dirichlet.Dx_smul (hφ n) hrot.1]
    rfl
  simp_rw [he]
  exact ((hu.smul_left hχ).add (h1.smul_left (Dirichlet.test_Dx hχ i))).add
    ((h0.smul_right (Dirichlet.test_Dx hrot i)).add (hd.smul_right hrot))

/-- Localizing translations of stream functions preserves both graph limits. -/
theorem limits {χ : Plane → ℝ} (hχ : SmoothTest univ χ) {ψ : ℕ → Plane → ℝ}
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) {v : Field} {D : Force} (hv : MemLp v 2 volume)
    (hD : MemLp D 2 volume)
    (h₁ : Tendsto (fun n => eLpNorm (Geometry.streamVelocity (ψ n) - v) 2 volume) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => eLpNorm (grad (Geometry.streamVelocity (ψ n)) - D) 2 volume)
      atTop (𝓝 0))
    {z : ℕ → Plane} (hz : Tendsto z atTop (𝓝 0)) :
    (Tendsto (fun n => eLpNorm (Geometry.streamVelocity (pushed χ (ψ n) (z n)) - v)
      2 volume) atTop (𝓝 0)) ∧
    Tendsto (fun n => eLpNorm (grad (Geometry.streamVelocity (pushed χ (ψ n) (z n))) - D)
      2 volume) atTop (𝓝 0) := by
  let φ (n : ℕ) := inc (ψ n) (z n)
  have hφ (n) : ContDiff ℝ ∞ (φ n) := smooth_inc (hψ n) _
  have he (n) : streamVelocity (φ n) = inc (streamVelocity (ψ n)) (z n) :=
    stream_inc (hψ n) _
  have hg (n) : grad (streamVelocity (φ n)) = inc (grad (streamVelocity (ψ n))) (z n) := by
    rw [he, grad_inc (smooth_streamVelocity (hψ n))]
  have hvel : Vanishes (fun n => streamVelocity (φ n)) := by
    simp_rw [he]
    exact moving_inc hv h₁ hz
  have hgrad : Vanishes (fun n => grad (streamVelocity (φ n))) := by
    simp_rw [hg]
    exact moving_inc hD h₂ hz
  obtain ⟨hc,hc'⟩ := cutoff hχ hφ (small_stream_inc hψ hv h₁ hz) hvel hgrad
  have hp (n) : streamVelocity (pushed χ (ψ n) (z n)) =
      streamVelocity (ψ n) + streamVelocity (χ * φ n) :=
    stream_add (hψ n) (hχ.1.mul (hφ n))
  have hp' (n) : grad (streamVelocity (pushed χ (ψ n) (z n))) =
      grad (streamVelocity (ψ n)) + grad (streamVelocity (χ * φ n)) := by
    rw [hp]
    exact grad_add (smooth_streamVelocity (hψ n)) (smooth_streamVelocity (hχ.1.mul (hφ n)))
  have hu : Vanishes (fun n => streamVelocity (ψ n) - v) := h₁
  have hd : Vanishes (fun n => grad (streamVelocity (ψ n)) - D) := h₂
  constructor
  · simp_rw [hp, add_sub_right_comm]
    exact hu.add hc
  · simp_rw [hp', add_sub_right_comm]
    exact hd.add hc'

theorem limits_two {χ : Plane → ℝ} (hχ : SmoothTest univ χ) {ψ : ℕ → Plane → ℝ}
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) {v : Field} (hv : MemLp v 2 volume)
    (h₁ : Tendsto (fun n => eLpNorm (Geometry.streamVelocity (ψ n) - v) 2 volume) atTop (𝓝 0))
    {z : ℕ → Plane} (hz : Tendsto z atTop (𝓝 0)) :
    (Tendsto (fun n => eLpNorm (Geometry.streamVelocity (pushed χ (ψ n) (z n)) - v)
      2 volume) atTop (𝓝 0)) := by
  let φ (n : ℕ) := inc (ψ n) (z n)
  have hφ (n) : ContDiff ℝ ∞ (φ n) := smooth_inc (hψ n) _
  have he (n) : streamVelocity (φ n) = inc (streamVelocity (ψ n)) (z n) :=
    stream_inc (hψ n) _
  have hvel : Vanishes (fun n => streamVelocity (φ n)) := by
    simp_rw [he]
    exact moving_inc hv h₁ hz
  have h0 : Vanishes φ := small_stream_inc hψ hv h₁ hz
  have hc : Vanishes (fun n => streamVelocity (χ * φ n)) := by
    simp_rw [fun n => Dirichlet.stream_mul hχ.1 (hφ n)]
    exact (hvel.smul_left hχ).add (h0.smul_right (smoothTest_streamVelocity hχ))
  have hp (n) : streamVelocity (pushed χ (ψ n) (z n)) =
      streamVelocity (ψ n) + streamVelocity (χ * φ n) :=
    stream_add (hψ n) (hχ.1.mul (hφ n))
  have hu : Vanishes (fun n => streamVelocity (ψ n) - v) := h₁
  simp_rw [hp, add_sub_right_comm]
  exact hu.add hc

end Finn.GraphShift
