-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.FiniteCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.FiniteSlice

open Finn.Finite EnergyTest EnergyVariational Vorticity

/-! Scalar time slices of a finite-interval variational solution. The time
tests may meet zero, so the primitive of the rate has no additive constant.
The velocity may be given only up to almost-everywhere equality. -/

variable {k : ℝ}

/-- The backward primitive of an interior test vanishes near the upper
endpoint. Cutting it off at negative times leaves its derivative unchanged
on the interval of integration. -/
private theorem backward_test (hk : 0 < k) {ξ : Speed} (hξ : TimeTest (Ioo 0 k) ξ) :
    ∃ η, TimeTest (Iio k) η ∧ EqOn (deriv η) ξ (Ioo 0 k) := by
  let A (t : ℝ) := ∫ s in k..t, ξ s
  have hd (t : ℝ) : HasDerivAt A (ξ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hξ.1.continuous.intervalIntegrable k t)
      (hξ.1.continuous.stronglyMeasurableAtFilter _ _) hξ.1.continuous.continuousAt
  have ha : ContDiff ℝ ∞ A := by
    rw [contDiff_infty_iff_deriv, show deriv A = ξ from funext fun t => (hd t).deriv]
    exact ⟨fun t => (hd t).differentiableAt, hξ.1⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨k, k+1, hk, lt_add_one _⟩
  refine ⟨χ * A, ⟨χ.contDiff.mul ha, χ.hasCompactSupport.mul_right, ?_⟩, ?_⟩
  · have hc : IsCompact (insert 0 (tsupport ξ)) := hξ.2.1.insert 0
    obtain ⟨a,ha',hm⟩ := hc.exists_isMaxOn (insert_nonempty _ _) continuousOn_id
    have hak : a < k := by
      rcases ha' with rfl | ha'
      · exact hk
      · exact (hξ.2.2 ha').2
    refine Subset.trans (closure_minimal ?_ isClosed_Iic) (Iic_subset_Iio.mpr hak)
    intro t ht
    by_contra h
    have hat : a < t := lt_of_not_ge h
    have hz : A t = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards with s hs
      have hs' : a < s := (lt_min hak hat).trans hs.1
      exact image_eq_zero_of_notMem_tsupport (fun hs'' =>
        hs'.not_ge (hm (mem_insert_of_mem _ hs'')))
    exact ht (by rw [Pi.mul_apply, hz, mul_zero])
  · intro t ht
    have he : χ * A =ᶠ[𝓝 t] A := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hχ : χ s = 1 := χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hs.1.le]
        exact hs.2.le)
      rw [Pi.mul_apply, hχ, one_mul]
    exact ((hd t).congr_of_eventuallyEq he).deriv

/-- Compare the weak scalar equation with the absolutely continuous
primitive of the rate. Its boundary term vanishes at zero because the
primitive starts there, even for a test which does not vanish there. -/
private theorem scalar_slice {f g : ℝ → ℝ} (hk : 0 < k)
    (hf : IntegrableOn f (Ioo 0 k)) (hg : IntegrableOn g (Ioo 0 k))
    (hw : ∀ η, TimeTest (Iio k) η →
      (∫ t in Ioo 0 k, deriv η t * f t + η t * g t) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 k), f t = ∫ s in Ioo 0 t, g s := by
  let P (t : ℝ) := ∫ s in (0:ℝ)..t, g s
  have hF := (intervalIntegrable_iff_integrableOn_Ioo_of_le hk.le).mpr hf
  have hG := (intervalIntegrable_iff_integrableOn_Ioo_of_le hk.le).mpr hg
  have hac : AbsolutelyContinuousOnInterval P 0 k :=
    hG.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hp : IntegrableOn P (Ioo 0 k) := by
    have hc := hac.continuousOn
    rw [uIcc_of_le hk.le] at hc
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hz : ∀ᵐ t ∂volume, t ∈ Ioo 0 k → (f - P) t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.sub hp).locallyIntegrableOn
    intro ξ hξ hc hs
    obtain ⟨η,hη,hd⟩ := backward_test hk ⟨hξ,hc,hs⟩
    have he : AbsolutelyContinuousOnInterval η 0 k :=
      (hη.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
    have hP : (∫ t in (0:ℝ)..k, deriv η t * P t + η t * g t) = 0 := by
      have hk' : η k = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
        (lt_irrefl k) (hη.2.2 h))
      have h := he.integral_deriv_mul_eq_sub hac
      rw [hk', show P 0 = 0 by simp [P], zero_mul, mul_zero, sub_zero] at h
      refine Eq.trans (intervalIntegral.integral_congr_ae ?_) h
      filter_upwards [hG.ae_hasDerivAt_integral] with t ht ht'
      have hdt : HasDerivAt P (g t) t := ht (uIoc_subset_uIcc ht') 0 left_mem_uIcc
      rw [hdt.deriv]
    have hi := hF.continuousOn_mul (contDiff_infty_iff_deriv.mp hη.1).2.continuous.continuousOn
    have hj := hG.continuousOn_mul he.continuousOn
    have hl := he.intervalIntegrable_deriv.mul_continuousOn hac.continuousOn
    have h := intervalIntegral.integral_sub (hi.add hj) (hl.add hj)
    rw [hP, sub_zero, intervalIntegral.integral_of_le hk.le,
      intervalIntegral.integral_of_le hk.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, hw η hη] at h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 k)
      (fun t ht => by rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs h)), zero_smul])]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hd ht, Pi.sub_apply, smul_eq_mul, mul_sub, add_sub_add_right_eq_sub]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hz,
    ae_restrict_mem measurableSet_Ioo] with t ht ht'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht'.1.le]
  exact sub_eq_zero.mp ht

variable {Ω : Set Plane} {h η : Speed} {b c e u : Flow} {F G : Stress} {v : Field}

private theorem dx_smul (hv : SmoothTest Ω v) (a : ℝ) (i : Fin 2) :
    Dx i (a • v) = a • Dx i v := by
  funext y
  rw [Dx, fderiv_const_smul (hv.1.differentiable (by simp) y)]
  rfl

private theorem separated_test (hη : TimeTest (Iio k) η) (hv : DualMild.Probe Ω v) :
    Test Ω (Iio k) (fun t => η t • v) := by
  have hc : IsCompact (tsupport η ×ˢ tsupport v) := hη.2.1.prod hv.1.2.1
  have hs : tsupport (Function.uncurry (fun t => η t • v)) ⊆ tsupport η ×ˢ tsupport v := by
    refine closure_minimal (fun p hp => ?_) hc.isClosed
    change η p.1 • v p.2 ≠ 0 at hp
    exact ⟨subset_tsupport _ (left_ne_zero_of_smul hp), subset_tsupport _ (right_ne_zero_of_smul hp)⟩
  refine ⟨(hη.1.comp contDiff_fst).smul (hv.1.1.comp contDiff_snd),
    hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans (prod_mono hη.2.2 hv.1.2.2), ?_⟩
  intro t y
  simp only [divV, dx_smul hv.1, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [show ∑ i, Dx i v y i = 0 from hv.2 y, mul_zero]

/-- Cancel one column of the Laplacian against the corresponding weak
gradient on a time slice where the graph trace is available. -/
private theorem term_zero {t : ℝ} {φ : Flow} (ht : ZeroTrace Ω (u t) (G t))
    (hφ : Test Ω (Iio k) φ) (i : Fin 2) :
    Integrable (fun y => DualMild.term u G φ i (t,y)) (dx Ω) ∧
      (∫ y, DualMild.term u G φ i (t,y) ∂dx Ω) = 0 := by
  have h₁ := (MildWeak.smooth_of_test hφ).space i
  have h₂ := h₁.space i
  have hi := inner_integrable ht.1 (h₂.probe.mem 2 t)
  have hj := inner_integrable (ht.2.1.eval i) (h₁.probe.mem 2 t)
  refine ⟨hi.add hj, ?_⟩
  unfold DualMild.term
  rw [integral_add hi hj]
  exact add_eq_zero_iff_neg_eq.mpr (DualMild.parts ht (h₁.probe.slice t) i).symm

private def separated (u b c e : Flow) (η : Speed) (v : Field) (t : ℝ) (y : Plane) : ℝ :=
  deriv η t * inner ℝ (u t y) (v y) + η t *
    (inner ℝ (b t y) (v y) + inner ℝ (c t y) (Dx 0 v y) + inner ℝ (e t y) (Dx 1 v y))

private theorem expand (hη : TimeTest (Iio k) η) (hv : SmoothTest Ω v) (t : ℝ) :
    let φ : Flow := fun r => η r • v
    EqOn (separated u b (load₀ h u F G) (load₁ F G) η v t)
      ((fun y => density h u b F φ (t,y)) - (fun y => DualMild.term u G φ 0 (t,y)) -
        (fun y => DualMild.term u G φ 1 (t,y))) Ω := by
  intro φ y _
  have hd : deriv (fun r => η r • v y) t = deriv η t • v y :=
    ((hη.1.differentiable (by simp) t).hasDerivAt.smul_const (v y)).deriv
  simp only [Pi.sub_apply, density, hd, DualMild.term, MildWeak.space, lap, pair, grad,
    Fin.sum_univ_two, φ, dx_smul hv, Pi.smul_apply, separated, load₀, load₁,
    inner_add_right, inner_sub_left, inner_neg_left, real_inner_smul_left,
    real_inner_smul_right]
  ring

private theorem separated_integral {t : ℝ} (hv : SmoothTest Ω v)
    (hu : MemLp (u t) 2 (dx Ω)) (hb : MemLp (b t) 2 (dx Ω))
    (hc : MemLp (c t) 2 (dx Ω)) (he : MemLp (e t) 2 (dx Ω)) :
    deriv η t * pairing Ω (u t) v + η t * rates Ω b c e v (grad v) t =
      ∫ y, separated u b c e η v t y ∂dx Ω := by
  have hi := inner_integrable hu (DualMild.smooth_mem hv)
  have hj := inner_integrable hb (DualMild.smooth_mem hv)
  have hl := inner_integrable hc (DualMild.smooth_mem (Tested.smooth_Dx hv 0))
  have hr := inner_integrable he (DualMild.smooth_mem (Tested.smooth_Dx hv 1))
  simp only [separated, rates, grad, pairing]
  rw [← integral_add' hj hl, ← integral_add' (hj.add hl) hr,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) (((hj.add hl).add hr).const_mul _)]
  rfl

private theorem pairing_int (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    (hv : SmoothTest Ω v) :
    IntegrableOn (fun t => pairing Ω (b t) v) (Ioo 0 k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (inner_integrable hb ((DualMild.smooth_mem hv).comp_snd _)).integral_prod_left

private theorem scalar_equation (ho : IsOpen Ω) (hx : Raw Ω k h b F u G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    (hc : MemLp (Function.uncurry (load₀ h u F G)) 2 (cylinder Ω k))
    (he : MemLp (Function.uncurry (load₁ F G)) 2 (cylinder Ω k))
    (hv : DualMild.Probe Ω v) (hη : TimeTest (Iio k) η) :
    (∫ t in Ioo 0 k, deriv η t * pairing Ω (u t) v +
      η t * rates Ω b (load₀ h u F G) (load₁ F G) v (grad v) t) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hφ := separated_test hη hv
  obtain ⟨hi,hz⟩ := hx.weak _ hφ
  rw [integral_prod _ hi] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [hx.trace, hi.prod_right_ae, DualMild.slices hb, DualMild.slices hc,
    DualMild.slices he] with t ht hit hbt hct het
  obtain ⟨i₀,z₀⟩ := term_zero ht.1 hφ 0
  obtain ⟨i₁,z₁⟩ := term_zero ht.1 hφ 1
  rw [separated_integral hv.1 ht.1.1 hbt hct het]
  refine (setIntegral_congr_fun ho.measurableSet (expand hη hv.1 t)).trans ?_
  refine (integral_sub' (hit.sub i₀) i₁).trans ?_
  rw [integral_sub' hit i₀, z₀, z₁, sub_zero, sub_zero]

/-- Each fixed solenoidal probe recovers the time integral of the loads
almost everywhere. No common exceptional set or continuity is required. -/
theorem slices {Ω : Set Plane} {k : ℝ} {h : Speed} {b u : Flow} {F G : Stress}
    (ho : IsOpen Ω) (hk : 0 < k) (hh : MeasurableSpeed h)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    (hf : MemLp (Function.uncurry F) 2 (cylinder Ω k))
    (hx : Raw Ω k h b F u G) :
    Slices Ω k u b (load₀ h u F G) (load₁ F G) G := by
  have hm : MemLp (fun p : ℝ × Plane => h p.1 • u p.1 p.2) 2 (cylinder Ω k) := by
    refine hx.vel.norm.mono'
      ((hh.1.comp measurable_fst).aestronglyMeasurable.smul hx.vel.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh.2 p.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hh.2 _).2
  have hc : MemLp (Function.uncurry (load₀ h u F G)) 2 (cylinder Ω k) :=
    (hm.sub (hf.eval 0)).sub (hx.grad.eval 0)
  have he : MemLp (Function.uncurry (load₁ F G)) 2 (cylinder Ω k) :=
    (hf.eval 1).neg.sub (hx.grad.eval 1)
  refine ⟨hx.vel, hx.grad, hx.trace, hb, hc, he, ?_⟩
  intro v hv
  have ib := pairing_int hb hv.1
  have ic := pairing_int hc (Tested.smooth_Dx hv.1 0)
  have ie := pairing_int he (Tested.smooth_Dx hv.1 1)
  exact scalar_slice hk (pairing_int hx.vel hv.1) ((ib.add ic).add ie)
    (fun _ hη => scalar_equation ho hx hb hc he hv hη)

end Finn.FiniteSlice
