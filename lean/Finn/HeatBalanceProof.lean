-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ExtensionBalance
public import Finn.ExtensionDerivative
public import Finn.HeatPairSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.HeatBalanceProof

open Adjoint Extension

/-! ## The finite heat balance in Section 6

First recover the strong initial trace by averaging translations in L².
For positive lags we differentiate the Gaussian and integrate by parts on
the whole plane. Nonnegativity of the resulting dissipation permits the
fundamental theorem of calculus up to the initial endpoint.
-/

variable {u : Field} {t : ℝ}

/-- The L² contraction gives a finite spatial norm at every positive lag. -/
theorem heat_mem (hu : MemLp u 2 volume) (ht : 0 < t) :
    MemLp (heat u t) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    ((heat_contraction hu ht).trans_lt hu.eLpNorm_lt_top)

private theorem norm_two (hu : MemLp u 2 volume) :
    eLpNorm u 2 volume = (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num) hu.aestronglyMeasurable

private def shift (t : ℝ) (z : Plane) : Plane := -(Real.sqrt t • z)

private theorem difference (hu : MemLp u 2 volume) (ht : 0 < t) (x : Plane) :
    heat u t x - u x = ∫ z, u (shift t z + x) - u x ∂heatMeasure 1 := by
  have hi : Integrable (heatDensity t) :=
    Integrable.of_integral_ne_zero ((integral_heatDensity ht).trans_ne one_ne_zero)
  have he : heat u t x - u x = ∫ z, u (x-z) - u x ∂heatMeasure t := by
    rw [integral_heatMeasure ht, ← integral_sub_left_eq_self
      (fun z => heatDensity t z • (u (x-z) - u x)) volume x]
    simp only [sub_sub_cancel, smul_sub]
    rw [integral_sub (integrable_heat hu ht x) ((hi.comp_sub_left x).smul_const (u x)),
      integral_smul_const, integral_sub_left_eq_self, integral_heatDensity ht, one_smul]
    rfl
  rw [he, FreeLift.rescale ht]
  simp only [shift, sub_eq_add_neg, add_comm x]

private theorem difference_le (hu : MemLp u 2 volume) (hm : Measurable u) (ht : 0 < t) :
    eLpNorm (heat u t - u) 2 volume ≤
      ∫⁻ z, edist (DomAddAct.mk (shift t z) +ᵥ hu.toLp u) (hu.toLp u) ∂heatMeasure 1 := by
  let _ := probability_heatMeasure (τ := 1) one_pos
  let F := fun z x => ‖u (shift t z + x) - u x‖ₑ
  have hF : Measurable (Function.uncurry F) := by
    have hs : Continuous (shift t) := by unfold shift; fun_prop
    exact ((hm.comp ((hs.measurable.comp measurable_fst).add measurable_snd)).sub
      (hm.comp measurable_snd)).eNorm
  rw [norm_two ((heat_mem hu ht).sub hu)]
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x =>
    pow_le_pow_left (b := ∫⁻ z, F z x ∂heatMeasure 1) ?_ 2) (by norm_num))
    ((Minkowski.integral_le (heatMeasure 1) volume F hF).trans_eq ?_)
  · rw [Pi.sub_apply, difference hu ht]
    exact eNorm_integral_le_lintegral_eNorm _
  · refine lintegral_congr fun z => ?_
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp, norm_two]
    · rfl
    · exact (hu.comp_measurePreserving (measurePreserving_add_left volume (shift t z))).sub hu

private theorem trace_measurable (hu : MemLp u 2 volume) (hm : Measurable u) :
    Tendsto (fun t => eLpNorm (heat u t - u) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  let _ := probability_heatMeasure (τ := 1) one_pos
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  let v := hu.toLp u
  let d := fun t z => edist (DomAddAct.mk (shift t z) +ᵥ v) v
  have hc : Continuous (fun a : Plane => DomAddAct.mk a +ᵥ v) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have hdm (t) : Measurable (d t) :=
    ((hc.comp (show Continuous (shift t) by unfold shift; fun_prop)).edist continuous_const).measurable
  have hdb (t z) : d t z ≤ ENNReal.ofReal (‖v‖ + ‖v‖) := by
    unfold d
    rw [Lp.edist_dist]
    apply ENNReal.ofReal_le_ofReal
    simpa only [DomAddAct.norm_vadd_Lp] using
      dist_le_norm_add_norm (DomAddAct.mk (shift t z) +ᵥ v) v
  have hd0 (z : Plane) : Tendsto (fun t => d t z) (𝓝[>] 0) (𝓝 0) := by
    have hs : Continuous (fun t => shift t z) := by unfold shift; fun_prop
    have h : Continuous (fun t => d t z) := (hc.comp hs).edist continuous_const
    simpa [d, shift] using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hl := tendsto_lintegral_filter_of_dominated_convergence
    (μ := heatMeasure 1) (l := 𝓝[>] (0 : ℝ)) (F := d) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal (‖v‖ + ‖v‖)) (Eventually.of_forall hdm)
    (Eventually.of_forall fun t => ae_of_all _ (hdb t)) (by simp) (ae_of_all _ hd0)
  rw [lintegral_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hl (Eventually.of_forall fun _ => zero_le)
    (eventually_mem_nhdsWithin.mono fun _ ht => difference_le hu hm ht)

/-- Strong L² trace for a datum specified only up to null sets. -/
theorem heat_trace (hu : MemLp u 2 volume) :
    Tendsto (fun t => eLpNorm (heat u t - u) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  let v := hu.aemeasurable.mk u
  have he : u =ᵐ[volume] v := hu.aemeasurable.ae_eq_mk
  apply (trace_measurable (hu.ae_eq he) hu.aemeasurable.measurable_mk).congr'
  refine Eventually.of_forall fun t => ?_
  have hh : heat u t = heat v t := by
    funext y
    exact integral_congr_ae (he.mono fun z hz => congrArg (heatDensity t (y-z) • ·) hz)
  dsimp only
  rw [hh]
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub he.symm)

/-! ### Gaussian domination in space -/

/-- The positive convolution that bounds a vector-valued heat integral. -/
private def envelope (u : Field) (t : ℝ) (x : Plane) : ℝ :=
  ∫ z, ‖heatDensity t (x-z) • u z‖

private theorem envelope_mem (hu : MemLp u 2 volume) (ht : 0 < t) :
    MemLp (envelope u t) 2 volume := by
  let v : Field := fun z => ‖u z‖ • e₁
  have h1 : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.norm_eq]
  have hv : MemLp v 2 volume := by
    refine hu.of_le (hu.norm.aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun z => ?_)
    simp [v, norm_smul, h1]
  have he : envelope u t = fun x => ‖heat v t x‖ := by
    funext x
    simp only [envelope, heat, v, smul_smul, norm_smul,
      Real.norm_of_nonneg (heatDensity_nonneg ht _)]
    rw [integral_smul_const, norm_smul, h1, mul_one,
      Real.norm_of_nonneg (integral_nonneg fun z =>
        mul_nonneg (heatDensity_nonneg ht _) (norm_nonneg _))]
  rw [he]
  exact (heat_mem hv ht).norm

private def convolve (k : Plane → ℝ) (u : Field) : Field :=
  fun x => ∫ z, k (x-z) • u z

variable {k : Plane → ℝ} {c : ℝ}

private theorem kernel_bound (ht : 0 < t) {a : ℝ} {y : Plane}
    (h : |a| ≤ c * heatDensity t y) (v : Vec) :
    ‖a • v‖ ≤ c * ‖heatDensity t y • v‖ := by
  rw [norm_smul, Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg (heatDensity_nonneg ht _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private theorem convolve_bound (hu : MemLp u 2 volume) (ht : 0 < t)
    (hb : ∀ z, |k z| ≤ c * heatDensity t z) (x : Plane) :
    ‖convolve k u x‖ ≤ c * envelope u t x := by
  rw [envelope, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_heat hu ht x).norm.const_mul c)
    (ae_of_all _ fun z => ?_)
  exact kernel_bound ht (hb _) _

private theorem convolve_mem (hu : MemLp u 2 volume) (ht : 0 < t)
    (hk : Continuous k) (hb : ∀ z, |k z| ≤ c * heatDensity t z) :
    MemLp (convolve k u) 2 volume := by
  have hm : AEStronglyMeasurable (fun p : Plane × Plane => k (p.1-p.2) • u p.2)
      (volume.prod volume) :=
    (hk.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul
      hu.aestronglyMeasurable.comp_snd
  exact ((envelope_mem hu ht).const_mul c).mono' hm.integral_prod_right'
    (ae_of_all _ (convolve_bound hu ht hb))

private theorem kernel_eq (t : ℝ) : FreeLift.kernel t 0 0 = heatDensity t := by
  funext y
  simp [FreeLift.kernel, show ((0,0) : Plane) = 0 from rfl]

private theorem kernel_smooth (t : ℝ) : ContDiff ℝ ∞ (heatDensity t) := by
  rw [← kernel_eq]
  exact FreeLift.smooth_kernel t 0 0

private theorem kernel_derivs (ht : 0 < t) (i : Fin 2) (x : Plane) :
    |Dx i (heatDensity t) x| ≤ HeatPair.coeff t * heatDensity (2*t) x ∧
    |Dx i (Dx i (heatDensity t)) x| ≤ HeatPair.coeff t * heatDensity (2*t) x := by
  have he : HeatPair.K 0 t 0 = heatDensity t := by
    funext y
    simp [HeatPair.K_eq, FreeLift.displacement, show ((0,0) : Plane) = 0 from rfl]
  simpa only [he, HeatPair.wide, FreeLift.displacement, Pi.zero_apply,
    intervalIntegral.integral_zero, sub_zero, show ((0,0) : Plane) = 0 from rfl] using
    HeatPair.derivative_bounds ht 0 x i

private theorem kernel_lap (ht : 0 < t) (x : Plane) :
    densityRate t x = Dx 0 (Dx 0 (heatDensity t)) x + Dx 1 (Dx 1 (heatDensity t)) x := by
  have hk := kernel_eq t
  have he := FreeLift.backward (fun _ => 0) ht 0 x
  simp only [FreeLift.rate, FreeLift.displacement, intervalIntegral.integral_zero,
    sub_zero, hk, mul_zero, zero_mul, zero_div, add_zero, neg_zero, zero_sub,
    show ((0,0) : Plane) = 0 from rfl] at he
  rw [densityRate, radius, Real.sq_sqrt (by positivity), ← neg_inj, ← he]
  field_simp
  ring

private theorem coeff_pos (ht : 0 < t) : 0 < HeatPair.coeff t := by
  unfold HeatPair.coeff
  positivity

private theorem dx_smooth (hk : ContDiff ℝ ∞ k) (i : Fin 2) : ContDiff ℝ ∞ (Dx i k) :=
  (hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem integrable_kernel (hu : MemLp u 2 volume) (ht : 0 < t)
    (hk : Continuous k) (hb : ∀ z, |k z| ≤ c * heatDensity t z) (x : Plane) :
    Integrable (fun z => k (x-z) • u z) := by
  refine ((integrable_heat hu ht x).norm.const_mul c).mono'
    ((hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      hu.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  exact kernel_bound ht (hb _) _

/-- A common integrable bound in a neighborhood of the differentiation point. -/
private def majorant (u : Field) (t : ℝ) (x z : Plane) : ℝ :=
  (HeatPair.coeff t * (8 * Real.exp 1)) * ‖heatDensity (4 * (2*t)) (x-z) • u z‖

private theorem integrable_majorant (hu : MemLp u 2 volume) (ht : 0 < t) (x : Plane) :
    Integrable (majorant u t x) :=
  (integrable_heat hu (show 0 < 4 * (2*t) by positivity) x).norm.const_mul _

private theorem le_majorant (ht : 0 < t) {x y : Plane} (hd : radius (x-y) ^ 2 < 2*t)
    {a : ℝ} (z : Plane) (h : |a| ≤ HeatPair.coeff t * heatDensity (2*t) (y-z))
    (u : Field) : ‖a • u z‖ ≤ majorant u t x z := by
  refine kernel_bound (by positivity : 0 < 4 * (2*t)) (c := HeatPair.coeff t * (8 * Real.exp 1))
    (y := x-z) ?_ _
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left
    (density_bound (by positivity : 0 < 2*t) (by linarith) (by linarith) hd z)
    (coeff_pos ht).le)

private theorem axis_bound (L : Plane →L[ℝ] Vec) {B : ℝ} (hb : ∀ i, ‖L (axis i)‖ ≤ B) :
    ‖L‖ ≤ 2 * B := by
  have hn := (norm_nonneg _).trans (hb 0)
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v.1 • axis 0 + v.2 • axis 1 = v := by ext <;> simp [axis]
  calc
    _ = ‖v.1 • L (axis 0) + v.2 • L (axis 1)‖ := by rw [← map_smul, ← map_smul, ← map_add, hv]
    _ ≤ ‖v.1‖ * ‖L (axis 0)‖ + ‖v.2‖ * ‖L (axis 1)‖ := by
      rw [← norm_smul, ← norm_smul]
      exact norm_add_le _ _
    _ ≤ ‖v‖ * B + ‖v‖ * B := add_le_add
      (mul_le_mul (le_max_left _ _) (hb 0) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (le_max_right _ _) (hb 1) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private def firstMap (u : Field) (t : ℝ) (x z : Plane) : Plane →L[ℝ] Vec :=
  (fderiv ℝ (heatDensity t) (x-z)).smulRight (u z)

private theorem deriv_heat (hu : MemLp u 2 volume) (ht : 0 < t) (x : Plane) :
    Integrable (firstMap u t x) ∧
      HasFDerivAt (heat u t) (∫ z, firstMap u t x z) x := by
  have hm : AEStronglyMeasurable (firstMap u t x) volume := by
    apply (StrongDual.smulRightL ℝ Plane Vec).continuous₂.comp_aestronglyMeasurable₂ _
      hu.aestronglyMeasurable
    exact (((kernel_smooth t).continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  let S := {y | radius (x-y) ^ 2 < 2*t}
  have hs : S ∈ 𝓝 x := by
    have hc : Continuous (fun y => radius (x-y) ^ 2) := by unfold radius; fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [radius]; positivity))
  have hb (z : Plane) (y : Plane) (hy : y ∈ S) : ‖firstMap u t y z‖ ≤ 2 * majorant u t x z := by
    refine axis_bound _ fun i => ?_
    exact le_majorant ht hy z (kernel_derivs ht i (y-z)).1 u
  have hi := (integrable_majorant hu ht x).const_mul 2
  refine ⟨hi.mono' hm (ae_of_all _ fun z => hb z x (mem_of_mem_nhds hs)), ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => heatDensity t (y-z) • u z) (F' := firstMap u t) hs
    (Eventually.of_forall fun y => (integrable_heat hu ht y).1) (integrable_heat hu ht x)
    hm (ae_of_all _ hb) hi (ae_of_all _ fun z y _ => ?_)
  have hd := ((kernel_smooth t).differentiable (by simp) (y-z)).hasFDerivAt
  exact ((hasFDerivAt_comp_sub z).mpr hd).smul_const (u z)

private theorem dx_heat (hu : MemLp u 2 volume) (ht : 0 < t) (i : Fin 2) :
    Dx i (heat u t) = convolve (Dx i (heatDensity t)) u := by
  funext x
  obtain ⟨hi, hd⟩ := deriv_heat hu ht x
  rw [Dx, hd.fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

private def diagonal (u : Field) (t : ℝ) (i : Fin 2) : Field :=
  convolve (Dx i (Dx i (heatDensity t))) u

/-- Each column of the gradient belongs to L² at every positive lag. -/
theorem dx_heat_mem (hu : MemLp u 2 volume) (ht : 0 < t) (i : Fin 2) :
    MemLp (Dx i (heat u t)) 2 volume := by
  rw [dx_heat hu ht]
  exact convolve_mem hu (by positivity : 0 < 2*t) (dx_smooth (kernel_smooth t) i).continuous
    (fun z => (kernel_derivs ht i z).1)

private theorem diagonal_mem (hu : MemLp u 2 volume) (ht : 0 < t) (i : Fin 2) :
    MemLp (diagonal u t i) 2 volume :=
  convolve_mem hu (by positivity : 0 < 2*t)
    (dx_smooth (dx_smooth (kernel_smooth t) i) i).continuous
    (fun z => (kernel_derivs ht i z).2)

/-- Once the Fréchet derivative has identified the actual gradient, integration
by parts only requires a second derivative along the same coordinate axis. -/
private theorem second_line (hu : MemLp u 2 volume) (ht : 0 < t) (i : Fin 2) (x : Plane) :
    HasLineDerivAt ℝ (Dx i (heat u t)) (diagonal u t i x) x (axis i) := by
  let k := Dx i (heatDensity t)
  let p := fun r : ℝ => x + r • axis i
  have hp : p 0 = x := by simp [p]
  have hk : ContDiff ℝ ∞ k := dx_smooth (kernel_smooth t) i
  have hi (y) : Integrable (fun z => k (y-z) • u z) :=
    integrable_kernel hu (by positivity : 0 < 2*t) hk.continuous
      (fun z => (kernel_derivs ht i z).1) y
  have hi' (y) : Integrable (fun z => Dx i k (y-z) • u z) :=
    integrable_kernel hu (by positivity : 0 < 2*t) (dx_smooth hk i).continuous
      (fun z => (kernel_derivs ht i z).2) y
  have hs : {r | radius (x-p r) ^ 2 < 2*t} ∈ 𝓝 (0 : ℝ) := by
    have hc : Continuous (fun r => radius (x-p r) ^ 2) := by unfold radius p; fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [hp, radius]; positivity))
  have hd (z : Plane) (r : ℝ) : HasDerivAt (fun s => k (p s-z) • u z)
      (Dx i k (p r-z) • u z) r := by
    have hpr : HasDerivAt (fun s => p s-z) (axis i) r := by
      simpa only [p, one_smul] using
        ((((hasDerivAt_id' r).smul_const (axis i)).const_add x).sub_const z)
    exact (((hk.differentiable (by simp) (p r-z)).hasFDerivAt).comp_hasDerivAt r hpr).smul_const _
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z => k (p r-z) • u z) (F' := fun r z => Dx i k (p r-z) • u z)
    hs (Eventually.of_forall fun r => (hi (p r)).1) (hi (p 0)) (hi' (p 0)).1
    (ae_of_all _ fun z r hr => le_majorant ht hr z (kernel_derivs ht i (p r-z)).2 u)
    (integrable_majorant hu ht x) (ae_of_all _ fun z r _ => hd z r)).2
  rw [hp] at he
  rw [dx_heat hu ht]
  exact he

private theorem rate_eq (hu : MemLp u 2 volume) (ht : 0 < t) (x : Plane) :
    rate u t x = diagonal u t 0 x + diagonal u t 1 x := by
  have hi (i) := integrable_kernel hu (by positivity : 0 < 2*t)
    (dx_smooth (dx_smooth (kernel_smooth t) i) i).continuous
    (fun z => (kernel_derivs ht i z).2) x
  unfold diagonal convolve rate
  rw [← integral_add (hi 0) (hi 1)]
  simp only [kernel_lap ht, add_smul]

private theorem integrate_column (hu : MemLp u 2 volume) (ht : 0 < t) (i : Fin 2) :
    (∫ x, inner ℝ (heat u t x) (diagonal u t i x)) = -(∫ x, ‖Dx i (heat u t) x‖ ^ 2) := by
  have hv := heat_mem hu ht
  have hd := dx_heat_mem hu ht i
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := heat u t) (g := Dx i (heat u t))
    (f' := Dx i (heat u t)) (g' := diagonal u t i) (v := axis i)
    (Tested.integrable_inner hd hd) (Tested.integrable_inner hv (diagonal_mem hu ht i))
    (Tested.integrable_inner hv hd)
    (fun x _ => ((deriv_heat hu ht x).2.differentiableAt.hasFDerivAt.hasLineDerivAt _))
    (fun x _ => second_line hu ht i x)
  simp_rw [← real_inner_self_eq_norm_sq]
  exact he

private theorem size_sq (v : Field) (x : Plane) :
    matrixSize (grad v x) ^ 2 = ‖Dx 0 v x‖ ^ 2 + ‖Dx 1 v x‖ ^ 2 := by
  rw [matrixSize, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  rfl

private theorem square_int (hu : MemLp u 2 volume) : Integrable (fun x => ‖u x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

/-- The spatial integral of the squared matrix norm is finite at positive lag. -/
theorem grad_sq_integrable (hu : MemLp u 2 volume) (ht : 0 < t) :
    Integrable (fun x => matrixSize (grad (heat u t) x) ^ 2) := by
  simp only [size_sq]
  exact (square_int (dx_heat_mem hu ht 0)).add (square_int (dx_heat_mem hu ht 1))

/-- Whole-plane spatial integration by parts, with all three products
in each column integrable by the L² bounds above. -/
theorem space_energy (hu : MemLp u 2 volume) (ht : 0 < t) :
    (∫ x, inner ℝ (heat u t x) (rate u t x)) =
      -(∫ x, matrixSize (grad (heat u t) x) ^ 2) := by
  have hi (i) := Tested.integrable_inner (heat_mem hu ht) (diagonal_mem hu ht i)
  have hs (i) := square_int (dx_heat_mem hu ht i)
  simp only [rate_eq hu ht, inner_add_right, size_sq]
  rw [integral_add (hi 0) (hi 1), integrate_column hu ht, integrate_column hu ht,
    integral_add (hs 0) (hs 1), neg_add]

/-! ### Time differentiation away from zero -/

private theorem rate_mem (hu : MemLp u 2 volume) (ht : 0 < t) :
    MemLp (rate u t) 2 volume :=
  ((diagonal_mem hu ht 0).add (diagonal_mem hu ht 1)).ae_eq
    (ae_of_all _ fun x => (rate_eq hu ht x).symm)

private theorem wider (ht : 0 < t) {s : ℝ} (hl : t/2 < s) (hr : s < 2*t) (z : Plane) :
    heatDensity s z ≤ 8 * Real.exp 1 * heatDensity (4*t) z := by
  simpa only [sub_zero] using
    density_bound (x := z) (y := z) ht hl hr (by simp [radius]; positivity) 0

private theorem time_bound (hu : MemLp u 2 volume) (ht : 0 < t)
    {s : ℝ} (hs : s ∈ Ioo (t/2) (2*t)) (x : Plane) :
    ‖2 * inner ℝ (heat u s x) (rate u s x)‖ ≤ 2 *
      ((8 * Real.exp 1 * envelope u (4*t) x) *
      (8 / t * (8 * Real.exp 1) * envelope u (4*(2*t)) x)) := by
  have hp : 0 < s := by linarith [hs.1]
  have hh : ‖heat u s x‖ ≤ 8 * Real.exp 1 * envelope u (4*t) x := by
    refine convolve_bound (k := heatDensity s) hu (by positivity) (fun z => ?_) x
    rw [abs_of_nonneg (heatDensity_nonneg hp _)]
    exact wider ht hs.1 hs.2 z
  have hr : ‖rate u s x‖ ≤ 8 / t * (8 * Real.exp 1) * envelope u (4*(2*t)) x := by
    refine convolve_bound (k := densityRate s) hu (by positivity) (fun z => ?_) x
    rw [mul_assoc]
    exact (densityRate_le hp z).trans (mul_le_mul
      ((div_le_div_iff₀ hp ht).mpr (by linarith [hs.1]))
      (wider (by positivity : 0 < 2*t) (by linarith [hs.1]) (by linarith [hs.2]) z)
      (heatDensity_nonneg (by positivity) _) (by positivity))
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul hh hr (norm_nonneg _) ((norm_nonneg _).trans hh))) (by norm_num)

/-- The ordinary heat energy has derivative minus twice the squared
Frobenius norm of the gradient, integrated over the plane. -/
theorem energy_deriv (hu : MemLp u 2 volume) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, ‖heat u s x‖ ^ 2)
      (-(2 * ∫ x, matrixSize (grad (heat u t) x) ^ 2)) t := by
  have hn : Ioo (t/2) (2*t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have h₁ := (envelope_mem hu (by positivity : 0 < 4*t)).const_mul (8 * Real.exp 1)
  have h₂ := (envelope_mem hu (by positivity : 0 < 4*(2*t))).const_mul (8 / t * (8 * Real.exp 1))
  have hb := (h₁.integrable_mul h₂).const_mul 2
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => ‖heat u s x‖ ^ 2) volume := by
    filter_upwards [hn] with s hs
    exact (square_int (heat_mem hu (by linarith [hs.1] : 0 < s))).1
  have hi := (Tested.integrable_inner (heat_mem hu ht) (rate_mem hu ht)).const_mul 2
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => ‖heat u s x‖ ^ 2)
    (F' := fun s x => 2 * inner ℝ (heat u s x) (rate u s x)) hn hm
    (square_int (heat_mem hu ht)) hi.1 (ae_of_all _ fun x _ hs => time_bound hu ht hs x)
    hb (ae_of_all _ fun x s hs =>
      (heat_rate hu (by linarith [hs.1] : 0 < s) x).2.norm_sq)).2
  rw [integral_const_mul, space_energy hu ht, mul_neg] at hd
  exact hd

/-! ### Recovering the endpoint and integrating the energy derivative -/

private theorem norm_sq_eq (hu : MemLp u 2 volume) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hu.coeFn_toLp.mono fun x hx => ?_)
  simp only [hx, real_inner_self_eq_norm_sq]

private def profile (u : Field) (s : ℝ) : Field := if 0 < s then heat u s else u

private theorem profile_mem (hu : MemLp u 2 volume) (s : ℝ) :
    MemLp (profile u s) 2 volume := by
  unfold profile
  split
  · exact heat_mem hu ‹_›
  · exact hu

private def energy (u : Field) (s : ℝ) : ℝ := ∫ x, ‖profile u s x‖ ^ 2

private def dissipation (u : Field) (s : ℝ) : ℝ :=
  2 * ∫ x, matrixSize (grad (heat u s) x) ^ 2

private theorem dissipation_nonneg (u : Field) (s : ℝ) : 0 ≤ dissipation u s :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

private theorem continuous_initial (hu : MemLp u 2 volume) :
    ContinuousWithinAt (energy u) (Ioi 0) 0 := by
  let v := fun s => (profile_mem hu s).toLp (profile u s)
  have hv : Tendsto v (𝓝[>] 0) (𝓝 (hu.toLp u)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    apply (heat_trace hu).congr'
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    simp only [v, Lp.edist_toLp_toLp, profile, ite_eq_left (mem_Ioi.mp hs)]
  have he : energy u = fun s => ‖v s‖ ^ 2 := funext fun s => (norm_sq_eq (profile_mem hu s)).symm
  unfold ContinuousWithinAt
  have hz : energy u 0 = ‖hu.toLp u‖ ^ 2 := by
    rw [norm_sq_eq hu]
    simp [energy, profile]
  rw [hz, he]
  exact hv.norm.pow 2

private theorem negative_energy_deriv (hu : MemLp u 2 volume) (ht : 0 < t) :
    HasDerivAt (fun s => -energy u s) (dissipation u t) t := by
  have he := (energy_deriv hu ht).neg
  rw [neg_neg] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  simp only [energy, profile, ite_eq_left hs, Pi.neg_apply]

/-- The sign of the derivative gives integrability even for data whose
gradient is not in L² at time zero. -/
private theorem finite_identity (hu : MemLp u 2 volume) (ht : 0 < t) :
    IntegrableOn (dissipation u) (Ioc 0 t) ∧
    (∫ x, ‖heat u t x‖ ^ 2) + (∫ s in Ioc 0 t, dissipation u s) = ∫ x, ‖u x‖ ^ 2 := by
  have hc : ContinuousOn (fun s => -energy u s) (Icc 0 t) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hp
    · exact (continuous_initial hu).neg.insert.mono (fun y hy =>
        hy.1.eq_or_lt.elim (fun e => Or.inl e.symm) (fun l => Or.inr l))
    · exact (negative_energy_deriv hu hp).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => -energy u r) (dissipation u s) s :=
    fun _ hs => negative_energy_deriv hu hs.1
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd
    (fun s _ => dissipation_nonneg u s)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hi)
  rw [intervalIntegral.integral_of_le ht.le] at he
  simp only [energy, profile, ite_eq_left ht, lt_self_iff_false, ite_false] at he
  exact ⟨hi, by rw [he]; ring⟩

private theorem ofReal_energy (hu : MemLp u 2 volume) :
    ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) = eLpNorm u 2 volume ^ 2 := by
  rw [← norm_sq_eq hu, Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hu.eLpNorm_lt_top.ne]

/-- Section 6, the unshifted finite heat balance for every L² field. -/
theorem heatBalance (hu : MemLp u 2 volume) : Extension.HeatBalance u := by
  intro R hR
  obtain ⟨hi, he⟩ := finite_identity hu hR
  have hd : ENNReal.ofReal (∫ s in Ioc 0 R, dissipation u s) =
      2 * (∫⁻ s in Ioo (0 : ℝ) R, ∫⁻ x,
        ENNReal.ofReal (matrixSize (grad (heat u s) x) ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (dissipation_nonneg u)),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← lintegral_const_mul' _ _ (by norm_num)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [dissipation, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ofReal_integral_eq_lintegral_ofReal (grad_sq_integrable hu hs.1)
        (ae_of_all _ fun _ => sq_nonneg _)]
    norm_num
  rw [← ofReal_energy (heat_mem hu hR), ← hd, ← ofReal_energy hu,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg (dissipation_nonneg u)), he]

end Finn.HeatBalanceProof
