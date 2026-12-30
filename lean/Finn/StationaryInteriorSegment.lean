-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology AffineMap
open scoped ContDiff Convolution
namespace Finn.StationaryInterior

/-! Integrating a translated bump over a segment gives a smooth vector
field. Its divergence is exactly the difference of the endpoint bumps. -/

variable {k : Plane → ℝ} {a b x : Plane} {r : ℝ}

def tangent (d : Plane) : Vec := !₂[d.1, d.2]

def covector : Vec →L[ℝ] Plane →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem covector_axis (v : Vec) (i : Fin 2) : covector v (axis i) = v i := by
  change v 0 * (axis i).1 + v 1 * (axis i).2 = _
  fin_cases i <;> simp [axis]

private theorem covector_tangent (v : Vec) (d : Plane) :
    covector v d = inner ℝ v (tangent d) := by
  change v 0 * d.1 + v 1 * d.2 = _
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, tangent, mul_comm]

private theorem div_tangent (d : Plane) (hk : ContDiff ℝ ∞ k) (x : Plane) :
    divV (fun y => k y • tangent d) x = fderiv ℝ k x d := by
  have he : d = d.1 • axis 0 + d.2 • axis 1 := by ext <;> simp [axis]
  conv => rhs; arg 2; rw [he]
  simp [divV, Dx, Fin.sum_univ_two, fderiv_smul_const (hk.differentiable (by simp) x),
    tangent, mul_comm]

def average (k : Plane → ℝ) (a b x : Plane) : ℝ :=
  ∫ t in (0:ℝ)..1, k (lineMap a b t - x)

def transport (k : Plane → ℝ) (a b : Plane) : Field :=
  fun x => average k a b x • tangent (b - a)

private theorem smooth_kernel (hk : ContDiff ℝ ∞ k) (a b : Plane) :
    ContDiff ℝ ∞ (fun p : Plane × ℝ => k (lineMap a b p.2 - p.1)) :=
  hk.comp (by simp only [lineMap_apply_module']; fun_prop)

private theorem smooth_average (hk : ContDiff ℝ ∞ k) (a b : Plane) :
    ContDiff ℝ ∞ (average k a b) :=
  (smooth_kernel hk a b).parametric_intervalIntegral

private theorem deriv_average (hk : ContDiff ℝ ∞ k) (a b x : Plane) :
    fderiv ℝ (average k a b) x = ∫ t in (0:ℝ)..1, -fderiv ℝ k (lineMap a b t - x) := by
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (a := 0) (b := 1) (x₀ := x) (f := fun y t => k (lineMap a b t - y))
    univ_mem ((smooth_kernel hk a b).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
  refine hd.fderiv.trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  have hh := ((hk.differentiable (by simp) (lineMap a b t - x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub (lineMap a b t))).fderiv
  refine hh.trans ?_
  apply ContinuousLinearMap.ext
  intro z
  simp

theorem div_transport (hk : ContDiff ℝ ∞ k) (a b x : Plane) :
    divV (transport k a b) x = k (a - x) - k (b - x) := by
  have hc : Continuous (fun t : ℝ => fderiv ℝ k (lineMap a b t - x)) :=
    (hk.continuous_fderiv (by simp)).comp (by simp only [lineMap_apply_module']; fun_prop)
  have h (t : ℝ) : HasDerivAt (fun s => k (lineMap a b s - x))
      (fderiv ℝ k (lineMap a b t - x) (b - a)) t :=
    (hk.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_lineMap.sub_const x)
  unfold transport
  rw [div_tangent _ (smooth_average hk a b), deriv_average hk, intervalIntegral.integral_neg]
  change -((∫ t in (0:ℝ)..1, fderiv ℝ k (lineMap a b t - x)) (b - a)) = _
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((hc.clm_apply continuous_const).intervalIntegrable _ _)]
  simp

private theorem kernel_zero (hs : Function.support k ⊆ Metric.closedBall 0 r)
    (hb : b ∈ Metric.ball a r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∉ Metric.closedBall a (r+r)) : k (lineMap a b t - x) = 0 := by
  by_contra hn
  have hl := (convex_ball a r).lineMap_mem
    (Metric.mem_ball_self (Metric.pos_of_mem_ball hb)) hb ht
  have h : dist x (lineMap a b t) ≤ r := by
    rw [dist_comm, dist_eq_norm]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hs hn
  exact hx (Metric.mem_closedBall.mpr
    ((dist_triangle _ _ _).trans (add_le_add h (Metric.mem_ball.mp hl).le)))

theorem transport_support (hs : Function.support k ⊆ Metric.closedBall 0 r)
    (hb : b ∈ Metric.ball a r) : tsupport (transport k a b) ⊆ Metric.closedBall a (r+r) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have hz : average k a b x = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact kernel_zero hs hb (Ioc_subset_Icc_self ht) hn
  exact hx (by simp [transport, hz])

theorem transport_test {Ω : Set Plane} (hk : ContDiff ℝ ∞ k)
    (hs : Function.support k ⊆ Metric.closedBall 0 r)
    (hb : b ∈ Metric.ball a r) (hΩ : Metric.closedBall a (r+r) ⊆ Ω) :
    SmoothTest Ω (transport k a b) :=
  ⟨(smooth_average hk a b).smul contDiff_const,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (transport_support hs hb),
    (transport_support hs hb).trans hΩ⟩

private theorem swap_compact {S : Set Plane} {f : ℝ → Plane → ℝ}
    (hf : Continuous f.uncurry) (hc : IsCompact S)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ S, f t x = 0) :
    (∫ x, ∫ t in (0:ℝ)..1, f t x) = ∫ t in (0:ℝ)..1, ∫ x, f t x := by
  have hi : Integrable f.uncurry
      ((volume.restrict (uIoc (0:ℝ) 1)).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict, uIoc_of_le zero_le_one]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod hc)).mono_set
      (prod_mono Ioc_subset_Icc_self (Subset.refl _))
  calc
    _ = ∫ x in S, ∫ t in (0:ℝ)..1, f t x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      apply intervalIntegral.integral_zero_ae
      filter_upwards with t ht
      rw [uIoc_of_le zero_le_one] at ht
      exact hs t (Ioc_subset_Icc_self ht) x hx
    _ = ∫ t in (0:ℝ)..1, ∫ x in S, f t x := (intervalIntegral_integral_swap hi).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact fun t ht => setIntegral_eq_integral_of_forall_compl_eq_zero (hs t ht)

private theorem average_pair (hk : Continuous k) (hs : Function.support k ⊆ Metric.closedBall 0 r)
    (hb : b ∈ Metric.ball a r) {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x, average k a b x * f x) =
      ∫ z, k z * ∫ t in (0:ℝ)..1, f (lineMap a b t - z) := by
  let A := fun (t : ℝ) x => k (lineMap a b t - x) * f x
  let B := fun (t : ℝ) z => k z * f (lineMap a b t - z)
  have hA : Continuous A.uncurry := by
    simp only [A, lineMap_apply_module']
    fun_prop
  have hB : Continuous B.uncurry := by
    simp only [B, lineMap_apply_module']
    fun_prop
  have h₁ := swap_compact hA (isCompact_closedBall a (r+r)) (fun t ht x hx => by
    simp [A, kernel_zero hs hb ht hx])
  have h₂ := swap_compact hB (isCompact_closedBall 0 r) (fun t _ x hx => by
    have hz : k x = 0 := by_contra fun hn => hx (hs hn)
    simp [B, hz])
  simp only [A, intervalIntegral.integral_mul_const] at h₁
  simp only [B, intervalIntegral.integral_const_mul] at h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  apply intervalIntegral.integral_congr
  intro t _
  simpa only [sub_sub_cancel] using
    integral_sub_left_eq_self (fun z => k z * f (lineMap a b t - z)) volume (lineMap a b t)

def bump (n : ℕ) : ContDiffBump (0 : Plane) :=
  let ρ := 1 / ((n:ℝ) + 1)
  have hp : 0 < ρ := by unfold ρ; positivity
  ⟨ρ/2, ρ, half_pos hp, half_lt_self hp⟩

def kernel (n : ℕ) := (bump n).normed volume

private theorem shrink : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem kernel_support (hr : 0 < r) :
    ∀ᶠ n in atTop, Function.support (kernel n) ⊆ Metric.closedBall 0 r := by
  filter_upwards [shrink.eventually (gt_mem_nhds hr)] with n hn
  rw [kernel, (bump n).support_normed_eq]
  exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_of_lt hn))

/-- Convergence to the segment current. After two applications of Fubini,
this is the usual approximate identity applied at the zero translation. -/
theorem transport_limit {F : Field} (hF : Continuous F) (hb : b ∈ Metric.ball a r) :
    Tendsto (fun n => ∫ x, inner ℝ (F x) (transport (kernel n) a b x)) atTop
      (𝓝 (curveIntegral (fun x => covector (F x)) (Path.segment a b))) := by
  let f (x : Plane) := inner ℝ (F x) (tangent (b - a))
  have hf : Continuous f := hF.inner continuous_const
  let g (z : Plane) := ∫ t in (0:ℝ)..1, f (lineMap a b t + z)
  have hg : Continuous g := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z t => f (lineMap a b t + z))
    exact hf.comp (show Continuous (fun p : Plane × ℝ => lineMap a b p.2 + p.1) by
      simp only [lineMap_apply_module']
      exact (continuous_snd.smul continuous_const |>.add continuous_const).add continuous_fst)
  have he : curveIntegral (fun x => covector (F x)) (Path.segment a b) = g 0 := by
    simp only [g, f, curveIntegral_segment, covector_tangent, add_zero]
  rw [he]
  refine (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (φ := bump) shrink hg 0).congr' ?_
  filter_upwards [kernel_support (Metric.pos_of_mem_ball hb)] with n hn
  have hk : Continuous (kernel n) := (bump n).continuous_normed
  have h := average_pair hk hn hb hf
  simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, g, zero_sub,
    ← sub_eq_add_neg, transport, real_inner_smul_right]
  exact h.symm

end Finn.StationaryInterior
