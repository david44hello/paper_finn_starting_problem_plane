-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.DualMildDensity
public import Finn.VorticityMean

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.TraceScalar

open EnergyTest Vorticity

/-! Scalar traces for the weak equation with arbitrary initial data.
The spatial derivatives stay on the probe. The boundary term at zero
fixes the constant of integration for each scalar pairing. -/

/-- The cylinder starts at zero, but the test may extend to negative times. -/
def Initial (Ω : Set Plane) (k : ℝ) (h : Speed) (u : Flow) (F : Stress) (f : Field) : Prop :=
  ∀ φ, Test Ω (Iio k) φ →
    Integrable (EnergyTest.density h u 0 F φ) (EnergyTest.cylinder Ω k) ∧
    (∫ p, EnergyTest.density h u 0 F φ p ∂EnergyTest.cylinder Ω k) = -pairing Ω f (φ 0)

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

/-- Identify the scalar function almost everywhere with the primitive
whose value at zero is prescribed by the weak boundary term. -/
private theorem scalar_trace {w g : ℝ → ℝ} {a : ℝ} (hk : 0 < k)
    (hw : IntegrableOn w (Ioo 0 k)) (hg : IntegrableOn g (Ioo 0 k))
    (heq : ∀ η, TimeTest (Iio k) η →
      (∫ t in Ioo 0 k, deriv η t * w t + η t * g t) = -(η 0 * a)) :
    ∃ l : ℝ → ℝ, ContinuousOn l (Icc 0 k) ∧ l 0 = a ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 k), w t = l t := by
  let P (t : ℝ) := a + ∫ s in (0:ℝ)..t, g s
  have hW := (intervalIntegrable_iff_integrableOn_Ioo_of_le hk.le).mpr hw
  have hG := (intervalIntegrable_iff_integrableOn_Ioo_of_le hk.le).mpr hg
  have ha : AbsolutelyContinuousOnInterval (fun _ => a) 0 k :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval P 0 k :=
    ha.add (hG.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hc := hac.continuousOn
  rw [uIcc_of_le hk.le] at hc
  have h₀ : P 0 = a := by simp [P]
  refine ⟨P, hc, h₀, ?_⟩
  have hp : IntegrableOn P (Ioo 0 k) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hz : ∀ᵐ t ∂volume, t ∈ Ioo 0 k → (w - P) t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hw.sub hp).locallyIntegrableOn
    intro ξ hξ hcomp hs
    obtain ⟨η,hη,hd⟩ := backward_test hk ⟨hξ,hcomp,hs⟩
    have he : AbsolutelyContinuousOnInterval η 0 k :=
      (hη.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
    have hP : (∫ t in (0:ℝ)..k, deriv η t * P t + η t * g t) = -(η 0 * a) := by
      have hk' : η k = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
        (lt_irrefl k) (hη.2.2 h))
      have h := he.integral_deriv_mul_eq_sub hac
      rw [hk', h₀, zero_mul, zero_sub] at h
      refine Eq.trans (intervalIntegral.integral_congr_ae ?_) h
      filter_upwards [hG.ae_hasDerivAt_integral] with t ht ht'
      have hdt : HasDerivAt P (g t) t :=
        (ht (uIoc_subset_uIcc ht') 0 left_mem_uIcc).const_add a
      rw [hdt.deriv]
    have hi := hW.continuousOn_mul (contDiff_infty_iff_deriv.mp hη.1).2.continuous.continuousOn
    have hj := hG.continuousOn_mul he.continuousOn
    have hl := he.intervalIntegrable_deriv.mul_continuousOn hac.continuousOn
    have h := intervalIntegral.integral_sub (hi.add hj) (hl.add hj)
    rw [hP, intervalIntegral.integral_of_le hk.le, intervalIntegral.integral_of_le hk.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, heq η hη, sub_self] at h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 k)
      (fun t ht => by rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs h)), zero_smul])]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hd ht, Pi.sub_apply, smul_eq_mul, mul_sub, add_sub_add_right_eq_sub]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hz] with t ht
  exact sub_eq_zero.mp ht

variable {Ω : Set Plane} {h η : Speed} {u : Flow} {F : Stress} {q : Field}

private theorem separated_test (hη : TimeTest (Iio k) η) (hq : DualMild.Probe Ω q) :
    Test Ω (Iio k) (fun t => η t • q) := by
  have hc : IsCompact (tsupport η ×ˢ tsupport q) := hη.2.1.prod hq.1.2.1
  have hs : tsupport (Function.uncurry (fun t => η t • q)) ⊆ tsupport η ×ˢ tsupport q := by
    refine closure_minimal (fun p hp => ?_) hc.isClosed
    change η p.1 • q p.2 ≠ 0 at hp
    exact ⟨subset_tsupport _ (left_ne_zero_of_smul hp), subset_tsupport _ (right_ne_zero_of_smul hp)⟩
  exact ⟨(hη.1.comp contDiff_fst).smul (hq.1.1.comp contDiff_snd),
    hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans (prod_mono hη.2.2 hq.1.2.2),
    fun t => (hq.smul (η t)).2⟩

/-- The spatial density of the time derivative of the scalar pairing. -/
private def spatial (h : Speed) (u : Flow) (F : Stress) (q : Field) (p : ℝ × Plane) : ℝ :=
  inner ℝ (u p.1 p.2) (lap q p.2) + inner ℝ (h p.1 • u p.1 p.2) (Dx 0 q p.2) -
    pair (F p.1 p.2) (grad q p.2)

private theorem spatial_integrable (hh : MeasurableSpeed h)
    (hu : MemLp (Function.uncurry u) 2 (cylinder Ω k))
    (hF : MemLp (Function.uncurry F) 2 (cylinder Ω k)) (hq : SmoothTest Ω q) :
    Integrable (spatial h u F q) (cylinder Ω k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hd : MemLp (fun p : ℝ × Plane => h p.1 • u p.1 p.2) 2 (cylinder Ω k) := by
    refine hu.norm.mono'
      ((hh.1.comp measurable_fst).aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh.2 p.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hh.2 _).2
  have hl : MemLp (lap q) 2 (dx Ω) :=
    memLp_finsetSum _ fun i _ => DualMild.smooth_mem (Tested.smooth_Dx (Tested.smooth_Dx hq i) i)
  have hg : MemLp (grad q) 2 (dx Ω) :=
    memLp_pi_iff.mpr fun i => DualMild.smooth_mem (Tested.smooth_Dx hq i)
  have hx := DualMild.smooth_mem (Tested.smooth_Dx hq 0)
  exact ((inner_integrable hu (hl.comp_snd _)).add
    (inner_integrable hd (hx.comp_snd _))).sub (DualMild.pair_integrable hF (hg.comp_snd _))

private theorem dx_smul (hq : SmoothTest Ω q) (a : ℝ) (i : Fin 2) :
    Dx i (a • q) = a • Dx i q := by
  funext y
  rw [Dx, fderiv_const_smul (hq.1.differentiable (by simp) y)]
  rfl

private theorem expand (hη : TimeTest (Iio k) η) (hq : SmoothTest Ω q) (t : ℝ) (y : Plane) :
    deriv η t * inner ℝ (u t y) (q y) + η t * spatial h u F q (t,y) =
      density h u 0 F (fun r => η r • q) (t,y) := by
  have hd : deriv (fun r => η r • q y) t = deriv η t • q y :=
    ((hη.1.differentiable (by simp) t).hasDerivAt.smul_const (q y)).deriv
  simp only [density, spatial, lap, pair, grad, Fin.sum_univ_two, dx_smul hq,
    dx_smul (Tested.smooth_Dx hq 0), dx_smul (Tested.smooth_Dx hq 1),
    Pi.zero_apply, Pi.smul_apply, hd, inner_zero_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- For each compact solenoidal probe the scalar pairing has a continuous
representative with the prescribed initial value. The exceptional set of
times may depend on the probe. -/
theorem slices {Ω : Set Plane} {k : ℝ} {h : Speed} {u : Flow} {F : Stress} {f : Field}
    (ho : IsOpen Ω) (hk : 0 < k) (hh : MeasurableSpeed h) (hf : Datum Ω f)
    (hu : MemLp (Function.uncurry u) 2 (EnergyTest.cylinder Ω k))
    (hF : MemLp (Function.uncurry F) 2 (EnergyTest.cylinder Ω k))
    (hi : Initial Ω k h u F f) (q : Field) (hq : DualMild.Probe Ω q) :
    ∃ l : ℝ → ℝ, ContinuousOn l (Icc 0 k) ∧ l 0 = pairing Ω f q ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 k), pairing Ω (u t) q = l t := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hq₂ := DualMild.smooth_mem hq.1
  have hw : Integrable (fun p : ℝ × Plane => inner ℝ (u p.1 p.2) (q p.2)) (cylinder Ω k) :=
    inner_integrable hu (hq₂.comp_snd _)
  have hg := spatial_integrable hh hu hF hq.1
  refine scalar_trace (w := fun t => pairing Ω (u t) q) hk
    hw.integral_prod_left hg.integral_prod_left ?_
  intro η hη
  have hzero : pairing Ω f (η 0 • q) = η 0 * pairing Ω f q := by
    simp only [pairing, Pi.smul_apply, real_inner_smul_right]
    exact (inner_integrable hf.1 hq₂).integral_smul (η 0)
  obtain ⟨hit, heq⟩ := hi _ (separated_test hη hq)
  rw [integral_prod _ hit, hzero] at heq
  refine Eq.trans (integral_congr_ae ?_) heq
  filter_upwards [hw.prod_right_ae, hg.prod_right_ae] with t hwt hgt
  rw [pairing, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hwt.const_mul _) (hgt.const_mul _)]
  exact setIntegral_congr_fun ho.measurableSet (fun y _ => expand hη hq.1 t y)

end Finn.TraceScalar
