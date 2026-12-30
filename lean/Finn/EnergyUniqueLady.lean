-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Poincare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.EnergyUnique

/-! Ladyzhenskaya's inequality with the spatial weak gradient of `ZeroTrace`.
The gradient norm here is the maximum of the two column norms. -/

def ladyConstant : ℝ≥0∞ :=
  (eLpNormLESNormFDerivOneConst (volume : Measure Plane) 2 : ℝ≥0∞) * 4

theorem ladyConstant_lt_top : ladyConstant < ⊤ := by
  unfold ladyConstant
  finiteness

private theorem norm_fderiv_le (f : Field) (x : Plane) :
    ‖fderiv ℝ f x‖ ≤ 2 * ‖grad f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hy : y = y.1 • axis 0 + y.2 • axis 1 := by ext <;> simp [axis]
  have h (i : Fin 2) (a : ℝ) (ha : ‖a‖ ≤ ‖y‖) :
      ‖a • fderiv ℝ f x (axis i)‖ ≤ ‖y‖ * ‖grad f x‖ := by
    rw [norm_smul]
    exact mul_le_mul ha (norm_le_pi_norm (grad f x) i) (norm_nonneg _) (norm_nonneg _)
  conv_lhs => rw [hy, map_add, map_smul, map_smul]
  exact (norm_add_le _ _).trans ((add_le_add (h 0 _ (norm_fst_le y))
    (h 1 _ (norm_snd_le y))).trans_eq (by ring))

private theorem sq_norm_eq {μ : Measure Plane} {f : Field} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) 2 μ = eLpNorm f 4 μ ^ 2 := by
  rw [eLpNorm_norm_rpow f hf zero_lt_two, ENNReal.rpow_two]
  norm_num

/-- Apply the endpoint Sobolev inequality in dimension two to |f|². -/
theorem lady_smooth {f : Field} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    eLpNorm f 4 volume ^ 2 ≤
      ladyConstant * (eLpNorm f 2 volume * eLpNorm (grad f) 2 volume) := by
  let v := fun x => ‖f x‖ ^ (2 : ℝ)
  have hv : ContDiff ℝ 1 v := hf.norm_rpow one_lt_two
  have hv' : HasCompactSupport v := hc.norm.rpow_const two_ne_zero
  have hp : NNReal.HolderConjugate (Module.finrank ℝ Plane) 2 := by
    simpa [Plane, Module.finrank_prod] using NNReal.HolderConjugate.two_two
  have hs := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure Plane) hv hv' hp
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at hs
  rw [← sq_norm_eq hf.continuous.aestronglyMeasurable]
  refine hs.trans ?_
  have h : eLpNorm (fderiv ℝ v) 1 volume ≤
      eLpNorm (fun x => 4 * ‖f x‖ * ‖grad f x‖) 1 volume := by
    refine eLpNorm_mono (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine (norm_fderiv_norm_rpow_le (x := x) (hf.differentiable one_ne_zero)
      (show (1 : ℝ) < 2 by norm_num)).trans ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (norm_fderiv_le f x) (by positivity)).trans_eq (by ring)
  have h' := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (p := 2) (q := 2)
    (f := f) (g := grad f) (μ := volume) (fun a b => 4 * ‖a‖ * ‖b‖) 4
    (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun _ => by simp)
    (show 0 < (1 : ℝ≥0∞) by norm_num)
  refine (mul_le_mul_right (h.trans h') _).trans_eq ?_
  unfold ladyConstant
  push_cast
  ring

private theorem norm_le_error {E : Type} [NormedAddCommGroup E] (f g : Plane → E) :
    eLpNorm f 2 volume ≤ eLpNorm (f - g) 2 volume + eLpNorm g 2 volume := by
  simpa only [sub_add_cancel] using
    (eLpNorm_add_le (μ := volume) (f := f - g) (g := g) (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private theorem lady_plane {u : Field} {G : Force} (hu : ZeroTrace univ u G) :
    eLpNorm u 4 volume ^ 2 ≤
      ladyConstant * (eLpNorm u 2 volume * eLpNorm G 2 volume) := by
  unfold ZeroTrace dx at hu
  rw [Measure.restrict_univ] at hu
  obtain ⟨hu, hG, f, hf, he, he'⟩ := hu
  obtain ⟨n, hn, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero he).exists_seq_tendsto_ae
  have h₁ := he.add (tendsto_const_nhds (x := eLpNorm u 2 volume))
  have h₂ := he'.add (tendsto_const_nhds (x := eLpNorm G 2 volume))
  rw [zero_add] at h₁ h₂
  have hlim := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.mul h₁ (.inr hG.eLpNorm_ne_top) h₂ (.inr hu.eLpNorm_ne_top))
    (.inr ladyConstant_lt_top.ne)
  rw [← sq_norm_eq hu.aestronglyMeasurable]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun k x => ‖f (n k) x‖ ^ (2 : ℝ)) ?_ ?_ ?_ ?_
  · filter_upwards [(hlim.comp hn.tendsto_atTop).eventually (gt_mem_nhds hb)] with k hk
    rw [sq_norm_eq (hf _).1.continuous.aestronglyMeasurable]
    exact (lady_smooth ((hf _).1.of_le (by simp)) (hf _).2.1).trans
      ((mul_le_mul_right (mul_le_mul' (norm_le_error _ u) (norm_le_error _ G)) _).trans hk.le)
  · exact fun k => (((hf (n k)).1.continuous.norm).rpow_const
      (fun _ => Or.inr (by norm_num))).aestronglyMeasurable
  · exact (hu.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
  · filter_upwards [hae] with x hx
    exact hx.norm.rpow_const (Or.inr (by norm_num))

variable {Ω : Set Plane} {u : Field} {G : Force}

/-- Zero extension and lower semicontinuity give a constant independent
of the obstacle. No spatial smoothness of the weak solution is required. -/
theorem lady (hΩ : MeasurableSet Ω) (hz : ZeroTrace Ω u G) :
    eLpNorm u 4 (dx Ω) ^ 2 ≤
      ladyConstant * (eLpNorm u 2 (dx Ω) * eLpNorm G 2 (dx Ω)) := by
  simpa only [dx, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet] using
    lady_plane (Poincare.zeroTrace_indicator hΩ hz)

abbrev cylinder (Ω : Set Plane) (s t : ℝ) : Measure (ℝ × Plane) :=
  (volume.restrict (Ioo s t)).prod (dx Ω)

theorem norm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

theorem norm_four_pow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 4 μ ^ 4 = ∫⁻ x, ‖f x‖ₑ ^ 4 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 4) (by norm_num) hf
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h
  simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] using h

variable {z : Flow} {D : Stress} {T : ℝ}

/-- Integrate the spatial inequality in time without choosing time-continuous
representatives or assuming strong continuity of the kinetic energy. -/
theorem lady_spacetime (hΩ : MeasurableSet Ω)
    (hz : AEStronglyMeasurable (Function.uncurry z) (cylinder Ω 0 T))
    (hD : MemLp (Function.uncurry D) 2 (cylinder Ω 0 T))
    (htr : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (z t) (D t))
    {M : ℝ≥0∞} (hM : M < ⊤) (hb : ∀ t ∈ Icc 0 T, eLpNorm (z t) 2 (dx Ω) ^ 2 ≤ M) :
    eLpNorm (Function.uncurry z) 4 (cylinder Ω 0 T) ^ 4 ≤
      ladyConstant ^ 2 * M * eLpNorm (Function.uncurry D) 2 (cylinder Ω 0 T) ^ 2 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [norm_four_pow hz, norm_two_sq hD.aestronglyMeasurable,
    lintegral_prod _ (hz.eNorm.pow_const (4 : ℕ)),
    lintegral_prod _ (hD.aestronglyMeasurable.eNorm.pow_const (2 : ℕ)),
    ← lintegral_const_mul' _ _ (ENNReal.mul_lt_top
      (ENNReal.pow_lt_top ladyConstant_lt_top) hM).ne]
  refine lintegral_mono_ae ?_
  filter_upwards [htr, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  simp only [Function.uncurry]
  rw [← norm_four_pow ht.1.aestronglyMeasurable, ← norm_two_sq ht.2.1.aestronglyMeasurable,
    show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ bot_le (lady hΩ ht) 2).trans ?_
  rw [mul_pow, mul_pow, ← mul_assoc]
  gcongr
  exact hb t (Ioo_subset_Icc_self ht')

theorem energy_memLp_four (hΩ : MeasurableSet Ω) (hz : EnergyClass Ω z T) :
    MemLp (Function.uncurry z) 4 (cylinder Ω 0 T) := by
  obtain ⟨hz, hsup, D, hD, htr⟩ := hz
  have h := lady_spacetime hΩ hz hD htr (ENNReal.pow_lt_top (n := 2) hsup)
    fun t ht => pow_le_pow_left₀ bot_le
      (le_biSup (fun t => eLpNorm (z t) 2 (dx Ω)) ht) 2
  have hfin := h.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ladyConstant_lt_top) (ENNReal.pow_lt_top hsup))
    (ENNReal.pow_lt_top hD.eLpNorm_lt_top))
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4 : ℝ≥0∞) ≠ 0)).mpr
    (lt_top_iff_ne_top.mpr fun he => ?_)
  rw [he] at hfin
  norm_num at hfin

end Finn.EnergyUnique
