-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.FiniteCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.FiniteCoercive

open Finn.Finite EnergyTest

/-! Test the finite-interval adjoint against the jet of (1+t)φ.
The time weight controls the velocity component even on unbounded domains.
The test may be nonzero at the initial time. -/

variable {Ω : Set Plane} {k : ℝ} {φ : Flow} {h : Speed}

private def weighted (φ : Flow) : Flow := fun t => (1 + t) • φ t

private theorem dx_weighted (hφ : Test Ω (Iio k) φ) (t : ℝ) (i : Fin 2) :
    Dx i (weighted φ t) = (1 + t) • Dx i (φ t) := by
  have hs := (MildWeak.smooth_of_test hφ).probe.smooth t
  funext y
  rw [weighted, Dx, fderiv_const_smul (hs.differentiable (by simp) y)]
  rfl

private theorem weighted_test (hφ : Test Ω (Iio k) φ) : Test Ω (Iio k) (weighted φ) := by
  have hp := (MildWeak.smooth_of_test hφ).probe.smul
    (h := fun t => 1 + t) (continuous_const.add continuous_id)
  refine ⟨(contDiff_const.add contDiff_fst).smul hφ.1, hp.compact, hp.supp, ?_⟩
  intro t y
  simp only [divV, dx_weighted hφ, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  rw [show ∑ i, Dx i (φ t) y i = 0 from hφ.2.2.2 t y, mul_zero]

private theorem jet_weighted (hφ : Test Ω (Iio k) φ) (p : ℝ × Plane) :
    jet (weighted φ) p = (1 + p.1) • jet φ p := by
  rw [jet, dx_weighted hφ, dx_weighted hφ]
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private theorem inner_triple (a b c d e f : Vec) :
    inner ℝ (triple a b c) (triple d e f) =
      inner ℝ a d + (inner ℝ b e + inner ℝ c f) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_two]
  rfl

private theorem triple_mem {a b c : ℝ × Plane → Vec} (ha : MemLp a 2 (cylinder Ω k))
    (hb : MemLp b 2 (cylinder Ω k)) (hc : MemLp c 2 (cylinder Ω k)) :
    MemLp (fun p => triple (a p) (b p) (c p)) 2 (cylinder Ω k) := by
  refine MemLp.of_eval_piLp fun i => ?_
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem smooth_mem (hφ : MildWeak.Smooth Ω (Iio k) φ) :
    MemLp (Function.uncurry φ) 2 (cylinder Ω k) := by
  unfold EnergyTest.cylinder dx
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact).restrict _

private theorem jet_mem (hφ : Test Ω (Iio k) φ) : MemLp (jet φ) 2 (cylinder Ω k) := by
  have hs := MildWeak.smooth_of_test hφ
  exact triple_mem (smooth_mem hs) (smooth_mem (hs.space 0)) (smooth_mem (hs.space 1))

private def drift (h : Speed) (φ : Flow) (p : ℝ × Plane) : Vec :=
  h p.1 • Dx 0 (φ p.1) p.2

private theorem drift_mem (hh : MeasurableSpeed h) (hφ : Test Ω (Iio k) φ) :
    MemLp (drift h φ) 2 (cylinder Ω k) := by
  have hd := smooth_mem ((MildWeak.smooth_of_test hφ).space 0)
  refine hd.norm.mono' ((hh.1.comp measurable_fst).aestronglyMeasurable.smul
    hd.aestronglyMeasurable) ?_
  filter_upwards with p
  rw [drift, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh.2 p.1).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hh.2 p.1).2

private theorem adj_mem (hh : MeasurableSpeed h) (hφ : Test Ω (Iio k) φ) :
    MemLp (adj h φ) 2 (cylinder Ω k) := by
  have hs := MildWeak.smooth_of_test hφ
  exact triple_mem ((smooth_mem hs.time).add (drift_mem hh hφ))
    (smooth_mem (hs.space 0)).neg (smooth_mem (hs.space 1)).neg

private theorem pack_ae {f : ℝ × Plane → Triple} (hf : MemLp f 2 (cylinder Ω k)) :
    ⇑(pack Ω k f) =ᵐ[cylinder Ω k] f := by
  rw [pack, dite_eq_left hf]
  exact hf.coeFn_toLp

private theorem ae_time (Ω : Set Plane) (k : ℝ) :
    ∀ᵐ p ∂cylinder Ω k, p.1 ∈ Ioo 0 k := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

private theorem norm_weighted (hφ : Test Ω (Iio k) φ) :
    ‖pack Ω k (jet (weighted φ))‖ ≤ (1 + k) * ‖pack Ω k (jet φ)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ae_time Ω k, pack_ae (jet_mem (weighted_test hφ)), pack_ae (jet_mem hφ)]
    with p ht hw hj
  rw [hw, hj, jet_weighted hφ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg zero_le_one ht.1.le)]
  exact mul_le_mul_of_nonneg_right (add_le_add_right ht.2.le _) (norm_nonneg _)

/-! Integration by parts in time. -/

private def timeRate (φ : Flow) (p : ℝ × Plane) : ℝ :=
  ‖φ p.1 p.2‖ ^ 2 + 2 * inner ℝ (weighted φ p.1 p.2) (MildWeak.time φ p.1 p.2)

private theorem time_integrable (hφ : Test Ω (Iio k) φ) :
    Integrable (timeRate φ) (cylinder Ω k) := by
  have hs := MildWeak.smooth_of_test hφ
  have hw := MildWeak.smooth_of_test (weighted_test hφ)
  exact (smooth_mem hs).norm.integrable_sq.add
    ((inner_integrable (smooth_mem hw) (smooth_mem hs.time)).const_mul 2)

private theorem time_slice (hk : 0 < k) (hφ : Test Ω (Iio k) φ) (y : Plane) :
    (∫ t in Ioo 0 k, timeRate φ (t, y)) = -(‖φ 0 y‖ ^ 2) := by
  have hs := MildWeak.smooth_of_test hφ
  have ht : ContDiff ℝ ∞ (fun t => φ t y) :=
    hs.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hc : Continuous (fun t => timeRate φ (t, y)) := by
    have hw := (weighted_test hφ).1.continuous.comp
      (continuous_id.prodMk (continuous_const (y := y)))
    have hd := hs.time.smooth.continuous.comp
      (continuous_id.prodMk (continuous_const (y := y)))
    exact (ht.continuous.norm.pow 2).add (continuous_const.mul (hw.inner hd))
  have hd (t : ℝ) : HasDerivAt (fun r => (1 + r) * ‖φ r y‖ ^ 2) (timeRate φ (t, y)) t := by
    have h₁ : HasDerivAt (fun r : ℝ => 1 + r) 1 t := (hasDerivAt_id' t).const_add 1
    have h₂ := (ht.differentiable (by simp) t).hasDerivAt.norm_sq
    simpa only [timeRate, weighted, Pi.smul_apply, real_inner_smul_left, MildWeak.time,
      one_mul, mul_left_comm (2 : ℝ)] using h₁.fun_mul h₂
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 k)
  rw [intervalIntegral.integral_of_le hk.le, integral_Ioc_eq_integral_Ioo,
    hs.probe.zero (show k ∉ Iio k by simp)] at he
  simpa using he

private theorem time_integral (hk : 0 < k) (hφ : Test Ω (Iio k) φ) :
    (∫ p, timeRate φ p ∂cylinder Ω k) = -(∫ y, ‖φ 0 y‖ ^ 2 ∂dx Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [integral_prod_symm _ (time_integrable hφ)]
  simp_rw [time_slice hk hφ]
  rw [integral_neg]

/-! Integration by parts in space. Each smooth slice belongs to its own
zero-trace graph via the constant approximating sequence. -/

private def driftRate (h : Speed) (φ : Flow) (p : ℝ × Plane) : ℝ :=
  2 * inner ℝ (weighted φ p.1 p.2) (drift h φ p)

private theorem drift_integrable (hh : MeasurableSpeed h) (hφ : Test Ω (Iio k) φ) :
    Integrable (driftRate h φ) (cylinder Ω k) :=
  (inner_integrable (smooth_mem (MildWeak.smooth_of_test (weighted_test hφ)))
    (drift_mem hh hφ)).const_mul 2

private theorem drift_integral (hh : MeasurableSpeed h) (hφ : Test Ω (Iio k) φ) :
    (∫ p, driftRate h φ p ∂cylinder Ω k) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [integral_prod _ (drift_integrable hh hφ)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  have hp := (MildWeak.smooth_of_test hφ).probe
  have hg : MemLp (grad (φ t)) 2 (dx Ω) :=
    memLp_pi_iff.mpr fun i => DualMild.smooth_mem (Tested.smooth_Dx (hp.slice t) i)
  have hz : ZeroTrace Ω (φ t) (grad (φ t)) :=
    ⟨hp.mem 2 t, hg, fun _ => φ t, fun _ => hp.slice t, by simp, by simp⟩
  have hc : (∫ y, inner ℝ (φ t y) (Dx 0 (φ t) y) ∂dx Ω) = 0 :=
    EnergyVariational.drift_zero hz 0
  simp only [driftRate, weighted, Pi.smul_apply, drift, real_inner_smul_left,
    real_inner_smul_right, integral_const_mul, hc, mul_zero, Pi.zero_apply]

/-- The difference between the two sides is (1+2t) times the squared
norm of the spatial gradient. -/
private theorem pointwise (hφ : Test Ω (Iio k) φ) (h : Speed) (p : ℝ × Plane)
    (ht : 0 < p.1) :
    inner ℝ (jet φ p) (jet φ p) + 2 * inner ℝ (jet (weighted φ) p) (adj h φ p) ≤
      timeRate φ p + driftRate h φ p := by
  rw [jet_weighted hφ, real_inner_smul_left, jet, adj, inner_triple, inner_triple]
  simp only [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
    timeRate, driftRate, weighted, Pi.smul_apply, real_inner_smul_left, MildWeak.time, drift]
  have he : 0 ≤ (1 + 2 * p.1) *
      (‖Dx 0 (φ p.1) p.2‖ ^ 2 + ‖Dx 1 (φ p.1) p.2‖ ^ 2) := by positivity
  linarith only [he]

private theorem work (hk : 0 < k) (hh : MeasurableSpeed h) (hφ : Test Ω (Iio k) φ) :
    ‖pack Ω k (jet φ)‖ ^ 2 +
        2 * inner ℝ (pack Ω k (jet (weighted φ))) (pack Ω k (adj h φ)) ≤
      -(∫ y, ‖φ 0 y‖ ^ 2 ∂dx Ω) := by
  have hu := L2.integrable_inner (𝕜 := ℝ) (pack Ω k (jet φ)) (pack Ω k (jet φ))
  have hw := (L2.integrable_inner (𝕜 := ℝ) (pack Ω k (jet (weighted φ)))
    (pack Ω k (adj h φ))).const_mul 2
  have ht := time_integrable hφ
  have hd := drift_integrable hh hφ
  calc
    _ ≤ ∫ p, timeRate φ p + driftRate h φ p ∂cylinder Ω k := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
        ← integral_const_mul, ← integral_add hu hw]
      refine integral_mono_ae (hu.add hw) (ht.add hd) ?_
      filter_upwards [ae_time Ω k, pack_ae (jet_mem hφ), pack_ae (jet_mem (weighted_test hφ)),
        pack_ae (adj_mem hh hφ)] with p hp hj hw' ha
      simp only [hj, hw', ha]
      exact pointwise hφ h p hp.1
    _ = _ := by rw [integral_add ht hd, time_integral hk hφ, drift_integral hh hφ, add_zero]

/-- Finite-interval coercivity with a constant independent of the domain and speed. -/
theorem bound {Ω : Set Plane} {k : ℝ} {h : Speed} (ho : IsOpen Ω) (hk : 0 < k)
    (hh : MeasurableSpeed h) {φ : Flow} (hφ : Test Ω (Iio k) φ) :
    ∃ w ∈ Jets Ω k, ‖w‖ ≤ (1 + k) * ‖pack Ω k (jet φ)‖ ∧
      ‖pack Ω k (jet φ)‖ ^ 2 ≤ 2 * (-inner ℝ w (pack Ω k (adj h φ))) := by
  refine ⟨pack Ω k (jet (weighted φ)), ⟨weighted φ, weighted_test hφ, rfl⟩,
    norm_weighted hφ, ?_⟩
  have h₀ : 0 ≤ ∫ y, ‖φ 0 y‖ ^ 2 ∂dx Ω :=
    setIntegral_nonneg ho.measurableSet (fun _ _ => sq_nonneg _)
  linarith only [work hk hh hφ, h₀]

end Finn.FiniteCoercive
