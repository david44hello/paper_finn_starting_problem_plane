-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StressEstimate
public import Finn.EnergyTestCore
public import Finn.EnergyUniqueDifference
import Finn.WindowDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Mixed

open EnergyUnique

/-- Applied testing in Section 6 with the full perturbation stress.
The gradient can be any witness for the graph limit of u - v. -/
def TestingBound (K : Set Plane) : Prop :=
  ∀ {a T : ℝ} {E u₀ : Field} {h : ℝ → ℝ} {u v : Flow} {G : Stress},
    MeasurableSet (exterior K a) → a ∈ Ioc (0 : ℝ) (1/4) → Lift E → Start h →
    WeakSolution (exterior K a) E h u₀ u → WeakSolution (exterior K a) E h 0 v →
    Datum (exterior K a) u₀ → 0 < T →
    MemLp (Function.uncurry G) 2 (cylinder (exterior K a) 0 T) →
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace (exterior K a) ((u - v) t) (G t)) →
    strainEnergy (exterior K a) (u - v) G T ≤
      2 * (eLpNorm u₀ 2 (dx (exterior K a)) ^ 2 +
        StressEstimate.interaction (exterior K a) v (u - v) T)

variable {K Ω : Set Plane} {E x z u₀ : Field} {D : Force} {h : ℝ → ℝ}
  {u v w : Flow} {G : Stress} {s T : ℝ}

/-- The full transport velocity has zero divergence against
interior tests. Its normal trace need not vanish. -/
def InteriorSolenoidal (Ω : Set Plane) (x : Field) : Prop :=
  ∀ φ : Plane → ℝ, SmoothTest Ω φ → (∫ y, ∑ i, x y i * Dx i φ y ∂dx Ω) = 0

private theorem integrable_div_test (hx : MemLp x 2 (dx Ω))
    {φ : Plane → ℝ} (hφ : SmoothTest Ω φ) :
    Integrable (fun y => ∑ i, x y i * Dx i φ y) (dx Ω) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hc : Continuous (Dx i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : MemLp (Dx i φ) 2 (dx Ω) := (hc.memLp_of_hasCompactSupport
    (μ := volume) (hφ.2.1.fderiv_apply ℝ (axis i))).restrict Ω
  exact (hx.eval_piLp i).integrable_mul hi

/-- Remove the lift only after restricting the scalar test to the fluid. -/
theorem interior_solenoidal (hE : Lift E) (hu : WeakSolution Ω E h u₀ u) (hs : 0 ≤ s) :
    InteriorSolenoidal Ω (u s) := by
  intro φ hφ
  have ht : SmoothTest univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have hd : Datum univ E :=
    Geometry.datum_of_smoothTest ⟨hE.1, hE.2.1, subset_univ _⟩ hE.2.2.2.1
  have he : (∫ y, ∑ i, E y i * Dx i φ y ∂dx Ω) = 0 := by
    unfold dx
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simpa only [dx, Measure.restrict_univ] using hd.2 φ ht
    · intro y hy
      have hn : y ∉ tsupport φ := fun he => hy (hφ.2.2 he)
      simp [Dx, fderiv_of_notMem_tsupport ℝ hn]
  have hL : MemLp E 2 (dx Ω) :=
    (hE.1.continuous.memLp_of_hasCompactSupport (μ := volume) hE.2.1).restrict Ω
  have hw := hu.2.2.1 s hs φ ht
  simp only [Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib] at hw
  rw [integral_add (integrable_div_test (hu.1.1 s hs) hφ)
    (integrable_div_test (hL.const_smul (h s)) hφ)] at hw
  simpa only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    integral_const_mul, he, mul_zero, add_zero] using hw

/-- Test the transport velocity against the gradient of the squared
length of a smooth approximant. -/
theorem cancel_smooth (hx : InteriorSolenoidal Ω x) (hz : SmoothTest Ω z) :
    (∫ y, pair (tensor z x y) (grad z y) ∂dx Ω) = 0 := by
  let q := fun y => ‖z y‖ ^ 2
  have hs : tsupport q ⊆ tsupport z := by
    apply closure_mono
    exact fun y hy he => hy (by simp [q, he])
  have hq : SmoothTest Ω q := ⟨hz.1.norm_sq ℝ,
    hz.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hz.2.2⟩
  have he (y : Plane) : ∑ i, x y i * Dx i q y = 2 * pair (tensor z x y) (grad z y) := by
    rw [pair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd := (hz.1.differentiable (by simp) y).hasFDerivAt.norm_sq.fderiv
    unfold Dx q
    rw [hd]
    change x y i * (2 • inner ℝ (z y) (grad z y i)) =
      2 * inner ℝ (x y i • z y) (grad z y i)
    rw [real_inner_smul_left, two_smul]
    ring
  have hc := hx q hq
  simp_rw [he, integral_const_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left two_ne_zero

private theorem transport_integrable {α : Type} [MeasurableSpace α] {μ : Measure α}
    {a b : α → Vec} {H : α → Tensor} (ha : MemLp a 4 μ) (hb : MemLp b 4 μ)
    (hH : MemLp H 2 μ) :
    Integrable (fun y => pair (fun i => a y i • b y) (H y)) μ := by
  have := four_four
  refine integrable_finsetSum _ fun i _ => ?_
  have ht := (ha.eval_piLp i).smul (r := 2) hb
  have hi := hH.eval i
  refine (ht.norm.integrable_mul hi.norm).mono'
    (ht.aestronglyMeasurable.inner hi.aestronglyMeasurable) ?_
  exact ae_of_all _ fun _ => norm_inner_le_norm _ _

private theorem transport_bound (hx : MemLp x 4 (dx Ω)) (hz : MemLp z 4 (dx Ω))
    (hD : MemLp D 2 (dx Ω)) :
    ‖∫ y, pair (tensor z x y) (D y) ∂dx Ω‖ₑ ≤
      (eLpNorm z 4 (dx Ω) * eLpNorm x 4 (dx Ω)) * (2 * eLpNorm D 2 (dx Ω)) := by
  have := four_four
  have hF : MemLp (tensor z x) 2 (dx Ω) :=
    memLp_pi_iff.mpr fun i => (hx.eval_piLp i).smul (r := 2) hz
  have hG := Window.matrix_memLp hD
  have hh : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have hp := Window.tensor_pairing_le (Ω := Ω) (F := tensor z x) (G := D) hh
    (by simpa using hF) (by simpa [tensorNorm] using hG.eLpNorm_lt_top)
  rw [ENNReal.ofReal_ofNat] at hp
  refine hp.trans (mul_le_mul' ?_ ?_)
  · simp only [tensorNorm, matrixSize_tensor]
    have h : eLpNorm ((fun y => ‖z y‖) * (fun y => ‖x y‖)) 2 (dx Ω) ≤
        eLpNorm (fun y => ‖z y‖) 4 (dx Ω) * eLpNorm (fun y => ‖x y‖) 4 (dx Ω) :=
      eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := fun y => ‖z y‖) (f := fun y => ‖x y‖)
        (by norm_num : (0:ℝ≥0∞) < 2)
    rw [eLpNorm_norm _ hz.aestronglyMeasurable, eLpNorm_norm _ hx.aestronglyMeasurable] at h
    exact h
  · have hb : eLpNorm (fun y => matrixSize (D y)) 2 (dx Ω) ≤
        eLpNorm ((2:ℝ) • (fun y => ‖D y‖)) 2 (dx Ω) := by
      refine eLpNorm_mono_real hG.aestronglyMeasurable fun y => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ matrixSize _ from Real.sqrt_nonneg _)]
      change matrixSize (D y) ≤ 2 * ‖D y‖
      rw [matrixSize, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc
        _ ≤ ∑ _ : Fin 2, ‖D y‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
        _ ≤ _ := by simp; nlinarith [sq_nonneg ‖D y‖]
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num), ENNReal.ofReal_ofNat,
      eLpNorm_norm _ hD.aestronglyMeasurable] at hb
    exact hb

private theorem smooth_trace {f : Field} (hf : SmoothTest Ω f) :
    ZeroTrace Ω f (grad f) := by
  have hg : MemLp (grad f) 2 (dx Ω) := by
    refine memLp_pi_iff.mpr fun i => ?_
    have hc : Continuous (Dx i f) :=
      (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport (μ := volume) (hf.2.1.fderiv_apply ℝ (axis i))).restrict _
  exact ⟨(hf.1.continuous.memLp_of_hasCompactSupport (μ := volume) hf.2.1).restrict _,
    hg, fun _ => f, fun _ => hf, by simp, by simp⟩

private theorem trace_four (hΩ : MeasurableSet Ω) (hz : ZeroTrace Ω z D) :
    MemLp z 4 (dx Ω) := by
  have h := (lady hΩ hz).trans_lt (ENNReal.mul_lt_top ladyConstant_lt_top
    (ENNReal.mul_lt_top hz.1.eLpNorm_lt_top hz.2.1.eLpNorm_lt_top))
  refine (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (lt_top_iff_ne_top.mpr fun he => ?_)
  rw [he] at h
  norm_num at h

private theorem approx_four (hΩ : MeasurableSet Ω) (hz : ZeroTrace Ω z D)
    {f : ℕ → Field} (hf : ∀ n, SmoothTest Ω (f n))
    (he : Tendsto (fun n => eLpNorm (f n - z) 2 (dx Ω)) atTop (𝓝 0))
    (hd : Tendsto (fun n => eLpNorm (grad (f n) - D) 2 (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - z) 4 (dx Ω)) atTop (𝓝 0) := by
  have hl := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.mul he (.inr ENNReal.zero_ne_top) hd (.inr ENNReal.zero_ne_top))
    (.inr ladyConstant_lt_top.ne)
  rw [mul_zero, mul_zero] at hl
  have hs : Tendsto (fun n => eLpNorm (f n - z) 4 (dx Ω) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze hl (fun _ => bot_le)
      (fun n => lady hΩ (zeroTrace_sub (smooth_trace (hf n)) hz))
  have h := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, ← ENNReal.rpow_two, ENNReal.rpow_rpow_inv two_ne_zero,
    ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2⁻¹)] using h

private theorem cancellation_error {f : Field} (hx : InteriorSolenoidal Ω x)
    (hx4 : MemLp x 4 (dx Ω)) (hz4 : MemLp z 4 (dx Ω)) (hD : MemLp D 2 (dx Ω))
    (hf : SmoothTest Ω f) :
    ‖∫ y, pair (tensor z x y) (D y) ∂dx Ω‖ₑ ≤
      eLpNorm (f - z) 4 (dx Ω) * eLpNorm x 4 (dx Ω) * (2 * eLpNorm D 2 (dx Ω)) +
      (eLpNorm (f - z) 4 (dx Ω) + eLpNorm z 4 (dx Ω)) * eLpNorm x 4 (dx Ω) *
        (2 * eLpNorm (grad f - D) 2 (dx Ω)) := by
  have hf4 : MemLp f 4 (dx Ω) :=
    (hf.1.continuous.memLp_of_hasCompactSupport (μ := volume) hf.2.1).restrict _
  have hd := (smooth_trace hf).2.1.sub hD
  have h₀ : Integrable (fun y => pair (tensor z x y) (D y)) (dx Ω) :=
    transport_integrable hx4 hz4 hD
  have h₁ : Integrable (fun y => pair (tensor (f - z) x y) (D y)) (dx Ω) :=
    transport_integrable hx4 (hf4.sub hz4) hD
  have h₂ : Integrable (fun y => pair (tensor f x y) ((grad f - D) y)) (dx Ω) :=
    transport_integrable hx4 hf4 hd
  have he : (∫ y, pair (tensor z x y) (D y) ∂dx Ω) +
      ((∫ y, pair (tensor (f - z) x y) (D y) ∂dx Ω) +
        ∫ y, pair (tensor f x y) ((grad f - D) y) ∂dx Ω) = 0 := by
    rw [← cancel_smooth hx hf]
    rw [← integral_add h₁ h₂, ← integral_add h₀ (h₁.fun_add h₂)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [pair, tensor, Pi.sub_apply, smul_sub, inner_sub_left, inner_sub_right,
      Finset.sum_sub_distrib]
    abel
  have hle : eLpNorm f 4 (dx Ω) ≤ eLpNorm (f - z) 4 (dx Ω) + eLpNorm z 4 (dx Ω) := by
    simpa only [sub_add_cancel] using
      (eLpNorm_add_le (μ := dx Ω) (f := f - z) (g := z) (by norm_num : (1:ℝ≥0∞) ≤ 4))
  rw [add_eq_zero_iff_eq_neg.mp he, eNorm_neg]
  exact (eNorm_add_le _ _).trans (add_le_add (transport_bound hx4 (hf4.sub hz4) hD)
    ((transport_bound hx4 hf4 hd).trans (mul_le_mul_left (mul_le_mul_left hle _) _)))

/-- The transport term vanishes for the actual weak gradient. Compact
approximation converges in L⁴ by Ladyzhenskaya, and in L² for gradients. -/
theorem cancellation (hΩ : MeasurableSet Ω) (hx : InteriorSolenoidal Ω x)
    (hx4 : MemLp x 4 (dx Ω)) (hz : ZeroTrace Ω z D) :
    (∫ y, pair (tensor z x y) (D y) ∂dx Ω) = 0 := by
  obtain ⟨f, hf, he, hd⟩ := hz.2.2
  have h4 := approx_four hΩ hz hf he hd
  have hz4 := trace_four hΩ hz
  have hD := hz.2.1
  have ha := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.mul_const h4 (.inr hx4.eLpNorm_ne_top))
    (.inr (ENNReal.mul_lt_top (by norm_num : (2:ℝ≥0∞) < ⊤) hD.eLpNorm_lt_top).ne)
  have hb := ENNReal.Tendsto.mul_const
    (h4.add (tendsto_const_nhds (x := eLpNorm z 4 (dx Ω)))) (.inr hx4.eLpNorm_ne_top)
  have hc := ENNReal.Tendsto.const_mul (a := 2) hd (.inr (by norm_num))
  have hlim := ha.add (ENNReal.Tendsto.mul hb (.inr (by simp)) hc
    (.inr (by rw [zero_add]; exact (ENNReal.mul_lt_top hz4.eLpNorm_lt_top hx4.eLpNorm_lt_top).ne)))
  simp only [zero_mul, mul_zero, zero_add] at hlim
  exact eNorm_eq_zero.mp (le_bot_iff.mp (ge_of_tendsto hlim (Eventually.of_forall
    fun n => cancellation_error hx hx4 hz4 hD (hf n))))

/-- In the energy rate the two terms carrying w in the first tensor
slot combine to transport by the full solution u. -/
private theorem rate_decomposition (hw : v + w = u) (G : Stress) (t : ℝ) (y : Plane) :
    EnergyTest.rate (w t y) 0 (negativeProduct v w t y) (G t y) =
      EnergyTest.rate (w t y) 0 (nonlinearStress v w t y) (G t y) -
        2 * pair (tensor (w t) (u t) y) (G t y) := by
  rw [← hw]
  simp only [EnergyTest.rate, nonlinearStress, negativeProduct, pair, tensor, Pi.sub_apply,
    Pi.add_apply, Pi.neg_apply, PiLp.add_apply, add_smul, inner_sub_left, inner_add_left,
    inner_neg_left, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

private theorem balance_reduced (hw : v + w = u)
    (hu4 : MemLp (Function.uncurry u) 4 (cylinder Ω 0 s))
    (hw4 : MemLp (Function.uncurry w) 4 (cylinder Ω 0 s))
    (hG : MemLp (Function.uncurry G) 2 (cylinder Ω 0 s))
    (hc : ∀ᵐ t ∂volume.restrict (Ioo 0 s),
      (∫ y, pair (tensor (w t) (u t) y) (G t y) ∂dx Ω) = 0)
    (he : EnergyTest.Balance Ω w 0 (nonlinearStress v w) G s) :
    EnergyTest.Balance Ω w 0 (negativeProduct v w) G s := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let A := fun p : ℝ × Plane => pair (tensor (w p.1) (u p.1) p.2) (G p.1 p.2)
  have hi : Integrable A (cylinder Ω 0 s) := transport_integrable hu4 hw4 hG
  have hz : (∫ p, A p ∂cylinder Ω 0 s) = 0 := by
    rw [integral_prod _ hi]
    exact integral_eq_zero_of_ae hc
  unfold EnergyTest.Balance at he ⊢
  simp only [Pi.zero_apply, rate_decomposition hw] at he ⊢
  refine ⟨he.1.sub (hi.const_mul 2), ?_⟩
  rw [integral_sub he.1 (hi.const_mul 2), integral_const_mul, hz, mul_zero, sub_zero]
  exact he.2

private theorem cancellation_ae (hΩ : MeasurableSet Ω) (hE : Lift E)
    (hu : WeakSolution Ω E h u₀ u) (hT : 0 < T)
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (w t) (G t)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ y, pair (tensor (w t) (u t) y) (G t y) ∂dx Ω) = 0 := by
  have hL : MemLp E 4 (dx Ω) :=
    (hE.1.continuous.memLp_of_hasCompactSupport (μ := volume) hE.2.1).restrict Ω
  filter_upwards [hz, (Fourth.slice_data hΩ (hu.2.2.2.1 T hT)).1,
    ae_restrict_mem measurableSet_Ioo] with t ht ht4 htp
  refine cancellation hΩ (interior_solenoidal hE hu htp.1.le) ?_ ht
  simpa only [add_sub_cancel_right] using ht4.sub (hL.const_smul (h t))

/-- Young's inequality retains one copy of the integrated dissipation.
The kinetic supremum and the dissipation at T each cost one copy of the
initial mass plus the interaction. -/
theorem strain_of_balance (hT : 0 < T) (had : EnergyTest.Admissible Ω T w G)
    (hinit : w 0 =ᵐ[dx Ω] u₀)
    (hbal : ∀ s ∈ Icc 0 T, EnergyTest.Balance Ω w 0 (negativeProduct v w) G s) :
    strainEnergy Ω w G T ≤
      2 * (eLpNorm u₀ 2 (dx Ω) ^ 2 + StressEstimate.interaction Ω v w T) := by
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) :
      eLpNorm (w s) 2 (dx Ω) ^ 2 + (∫⁻ t in Ioo 0 s, Poincare.dirichlet Ω (G t)) ≤
        eLpNorm u₀ 2 (dx Ω) ^ 2 + StressEstimate.interaction Ω v w T := by
    have hb := EnergyTest.tested_bound had hs (hbal s hs) (c := 0) ENNReal.zero_ne_top
      (fun t y => ENNReal.ofReal (‖v t y‖ ^ 2 * ‖w t y‖ ^ 2)) (by
        intro t y
        rw [zero_mul, zero_add]
        apply ENNReal.ofReal_le_ofReal
        have hy := EnergyTest.young_pair (negativeProduct v w t y) (G t y)
        have he : matrixSize (negativeProduct v w t y) = ‖v t y‖ * ‖w t y‖ := by
          rw [← matrixSize_tensor]
          simp [negativeProduct, matrixSize]
        rw [he, mul_pow] at hy
        simp only [EnergyTest.rate, Pi.zero_apply, inner_zero_left]
        linarith only [hy])
    rw [zero_mul, zero_mul, zero_add, EnergyTest.kinetic, EnergyTest.kinetic,
      eLpNorm_congr_ae hinit] at hb
    exact hb.trans (add_le_add le_rfl (lintegral_mono_set (Ioo_subset_Ioo_right hs.2)))
  rw [strainEnergy, two_mul]
  exact add_le_add (iSup₂_le fun s hs => le_self_add.trans (bound s hs))
    (le_add_self.trans (bound T ⟨hT.le,le_rfl⟩))

/-- Section 6 testing bound for a finite-energy solution minus the
solution started from rest. No X estimate or smallness is required. -/
theorem testing_bound (test : EnergyTest.Testing K) : TestingBound K := by
  intro a T E u₀ h u v G hΩ ha hE hh hu hv hi hT hG hz
  let Ω := exterior K a
  let w := u - v
  have hP := two_data_valid hΩ ha hE hh hu hv hi hT
  rw [forcing_eq_nonlinearStress] at hP
  obtain ⟨_, _, _, _, hf, hw, hinit, hsol, hweak, hm⟩ := hP
  have had : EnergyTest.Admissible Ω T w G := ⟨hw.1, hw.2.1, hG, hz, hsol, hweak⟩
  have hd (t : ℝ) : |h t| ≤ 1 := by
    have hr := ShiftDrift.start_range hh t
    rw [abs_of_nonneg hr.1]
    exact hr.2
  have hbal := test a ha T hT h hh.1.measurable hd w 0 (nonlinearStress v w) G had
    MemLp.zero hf (EnergyTest.forced_of_momentum hm)
  have hu4 := solution_memLp_four hΩ hE hh hu hT
  have hw4 := energy_memLp_four hΩ hw
  have hc := cancellation_ae hΩ hE hu hT hz
  refine strain_of_balance hT had hinit fun s hs => ?_
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have ht : volume.restrict (Ioo 0 s) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo_right hs.2)
  have hμ : cylinder Ω 0 s ≤ cylinder Ω 0 T := Measure.prod_mono ht le_rfl
  have he : v + w = u := by unfold w; abel
  exact balance_reduced he (hu4.mono_measure hμ) (hw4.mono_measure hμ) (hG.mono_measure hμ)
    (ae_mono ht hc) (hbal s hs)

end Finn.Mixed
