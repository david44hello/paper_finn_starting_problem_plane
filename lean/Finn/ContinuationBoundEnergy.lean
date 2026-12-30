-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.Continuation
public import Finn.MixedTest
import Finn.Difference

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation

open EnergyUnique InitialPerturb

/-! The response is tested with its actual forcing. It suffices to
identify the trial field with the response a.e. inside the balance
integral. The transport velocity has only interior divergence zero. -/

variable {Ω K : Set Plane} {a s T : ℝ} {E f : Field} {h : Speed}
  {v w x : Flow} {G : Stress} {R : Flow → Flow}

private theorem background_four (hΩ : MeasurableSet Ω) (hE : Lift E) (hh : Start h)
    (hv : Background Ω E h v) (hT : 0 < T) :
    MemLp (Function.uncurry v) 4 (slab Ω 0 T) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hL : MemLp E 4 (dx Ω) := (Tested.lift_memLp hE).restrict _
  have hlift : MemLp (fun p : ℝ × Plane => h p.1 • E p.2) 4 (slab Ω 0 T) := by
    apply (hL.comp_snd (volume.restrict (Ioo (0 : ℝ) T))).of_le
      ((hh.1.comp continuous_fst).smul (hE.1.continuous.comp continuous_snd)).aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    have hp := ShiftDrift.start_range hh p.1
    change ‖h p.1 • E p.2‖ ≤ ‖E p.2‖
    rw [norm_smul, Real.norm_of_nonneg hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  simpa only [Function.uncurry, Pi.sub_def, Pi.add_apply, Pi.smul_apply, add_sub_cancel_right]
    using! (energy_memLp_four hΩ (hv.energy T hT)).sub hlift

private theorem tensor_two {μ : Measure (ℝ × Plane)}
    (hv : MemLp (Function.uncurry v) 4 μ) (hw : MemLp (Function.uncurry w) 4 μ) :
    MemLp (fun p : ℝ × Plane => tensor (v p.1) (w p.1) p.2) 2 μ := by
  have := four_four
  exact memLp_pi_iff.mpr fun i => (hw.eval_piLp i).smul (r := 2) hv

/-- Test on a single slab, with the stress computed from x throughout. -/
private theorem response_balance (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : Start h)
    (test : EnergyTest.Testing K) (hr : Response (exterior K a) h v f R)
    (hT : 0 < T) (hx : Loc (exterior K a) x)
    (hv4 : MemLp (Function.uncurry v) 4 (slab (exterior K a) 0 T))
    (had : EnergyTest.Admissible (exterior K a) T (R x) G) :
    ∀ s ∈ Icc 0 T, EnergyTest.Balance (exterior K a) (R x) 0 (nonlinearStress v x) G s := by
  have hx4 := hx T hT
  have hF : MemLp (Function.uncurry (nonlinearStress v x)) 2 (slab (exterior K a) 0 T) :=
    ((tensor_two hv4 hx4).neg.sub (tensor_two hx4 hv4)).sub (tensor_two hx4 hx4)
  have hm : Momentum (exterior K a) (Ioo 0 T) h (R x) (nonlinearStress v x) := by
    intro φ hφ
    exact hr.momentum x hx φ
      ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans (prod_mono_left Ioo_subset_Ioi_self), hφ.2.2.2⟩
  have hd (r : ℝ) : |h r| ≤ 1 := by
    have hb := ShiftDrift.start_range hh r
    rw [abs_of_nonneg hb.1]
    exact hb.2
  exact test a ha T hT h hh.1.measurable hd (R x) 0 (nonlinearStress v x) G had
    MemLp.zero hF (EnergyTest.forced_of_momentum hm)

/-- Remove the lift against a test supported inside the fluid. -/
private theorem remove_lift {u : Field} {c : ℝ} (hE : Lift E)
    (hu : MemLp u 4 (dx Ω)) (hs : Solenoidal Ω (u + c • E)) :
    Mixed.InteriorSolenoidal Ω u := by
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
  have hL : MemLp E 4 (dx Ω) := (Tested.lift_memLp hE).restrict _
  have hw := hs φ ht
  simp only [Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib] at hw
  rw [integral_add (Difference.integrable_gradient hu ht)
    (Difference.integrable_gradient (hL.const_smul c) ht)] at hw
  simpa only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    integral_const_mul, he, mul_zero, add_zero] using hw

private theorem transport_vanishes (hΩ : MeasurableSet Ω) (hE : Lift E)
    (hv : Background Ω E h v) (had : EnergyTest.Admissible Ω T w G) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      (∫ y, pair (tensor (w r) ((v + w) r) y) (G r y) ∂dx Ω) = 0 := by
  have hw : EnergyClass Ω w T := ⟨had.meas, had.bounded, G, had.grad, had.trace⟩
  filter_upwards [had.trace, (Fourth.slice_data hΩ hw).1, ae_restrict_mem measurableSet_Ioo]
    with r htr hw4 hr
  have hrc := Ioo_subset_Icc_self hr
  have hv4 : MemLp (v r) 4 (dx Ω) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((le_iSup₂ (f := fun (t : ℝ) (_ : t ≥ 0) => eLpNorm (v t) 4 (dx Ω)) r hrc.1).trans_lt
        hv.four)
  have hu4 : MemLp ((v + w) r) 4 (dx Ω) := hv4.add hw4
  refine Mixed.cancellation hΩ (remove_lift (c := h r) hE hu4 ?_) hu4 htr
  have hvd : Datum Ω (v r + h r • E) :=
    ⟨(hv.weak.1 r hrc.1).add (((Tested.lift_memLp hE).restrict Ω).const_smul _),
      hv.sol r hrc.1⟩
  have hwd : Datum Ω (w r) := ⟨had.mem hrc, had.sol r hrc⟩
  rw [Pi.add_apply, add_right_comm]
  simpa only [one_smul] using Lift.solenoidal_add_smul hvd hwd 1

private theorem split_rate {y : Plane} (hex : x s y = w s y) (v : Flow) (D : Tensor) :
    EnergyTest.rate (w s y) 0 (negativeProduct v w s y) D =
      EnergyTest.rate (w s y) 0 (nonlinearStress v x s y) D -
        2 * pair (tensor (w s) ((v + w) s) y) D := by
  simp only [EnergyTest.rate, nonlinearStress, negativeProduct, pair, tensor, Pi.sub_apply,
    Pi.add_apply, Pi.neg_apply, PiLp.add_apply, hex, add_smul, inner_sub_left, inner_add_left,
    inner_neg_left, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- The only use of prefix equality in the energy test is the pointwise
algebra in the integrand. Neither endpoint needs a trace of the trial x. -/
private theorem reduce_balance (heq : EqTo Ω s x w)
    (hu4 : MemLp (Function.uncurry (v + w)) 4 (slab Ω 0 s))
    (hw4 : MemLp (Function.uncurry w) 4 (slab Ω 0 s))
    (hG : MemLp (Function.uncurry G) 2 (slab Ω 0 s))
    (hc : ∀ᵐ r ∂volume.restrict (Ioo 0 s),
      (∫ y, pair (tensor (w r) ((v + w) r) y) (G r y) ∂dx Ω) = 0)
    (he : EnergyTest.Balance Ω w 0 (nonlinearStress v x) G s) :
    EnergyTest.Balance Ω w 0 (negativeProduct v w) G s := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let J := fun p : ℝ × Plane => pair (tensor (w p.1) ((v + w) p.1) p.2) (G p.1 p.2)
  let L := fun F : Stress => fun p : ℝ × Plane =>
    EnergyTest.rate (w p.1 p.2) 0 (F p.1 p.2) (G p.1 p.2)
  have hi : Integrable J (slab Ω 0 s) := DualMild.pair_integrable (tensor_two hw4 hu4) hG
  have hz : (∫ p, J p ∂slab Ω 0 s) = 0 := by
    rw [integral_prod _ hi]
    exact integral_eq_zero_of_ae hc
  have he' : L (negativeProduct v w) =ᵐ[slab Ω 0 s]
      (fun p => L (nonlinearStress v x) p - 2 * J p) := by
    filter_upwards [heq] with p hp
    exact split_rate (s := p.1) (y := p.2) (x := x) (w := w) hp v (G p.1 p.2)
  have hl : Integrable (L (nonlinearStress v x)) (slab Ω 0 s) := he.1
  refine ⟨(hl.sub (hi.const_mul 2)).congr he'.symm, ?_⟩
  have heq' : (∫ p, L (negativeProduct v w) p ∂slab Ω 0 s) =
      ∫ p, L (nonlinearStress v x) p ∂slab Ω 0 s := by
    rw [integral_congr_ae he', integral_sub hl (hi.const_mul 2), integral_const_mul,
      hz, mul_zero, sub_zero]
  exact he.2.trans (congrArg (_ + ·) heq'.symm)

/-- The reduced stress leaves one Dirichlet integral with unit coefficient. -/
private theorem reduced_estimate (had : EnergyTest.Admissible Ω T w G)
    (hinit : w 0 =ᵐ[dx Ω] f) (hs : s ∈ Icc 0 T)
    (hb : EnergyTest.Balance Ω w 0 (negativeProduct v w) G s) :
    EnergyTest.kinetic Ω w s + stressMass Ω G s ≤
      eLpNorm f 2 (dx Ω) ^ 2 + StressEstimate.interaction Ω v w s := by
  have he := EnergyTest.tested_bound had hs hb (c := 0) ENNReal.zero_ne_top
    (fun t y => ENNReal.ofReal (‖v t y‖ ^ 2 * ‖w t y‖ ^ 2)) (by
      intro t y
      rw [zero_mul, zero_add]
      apply ENNReal.ofReal_le_ofReal
      have hy := EnergyTest.young_pair (negativeProduct v w t y) (G t y)
      have hsize : matrixSize (negativeProduct v w t y) = ‖v t y‖ * ‖w t y‖ := by
        rw [← matrixSize_tensor]
        simp [negativeProduct, matrixSize]
      rw [hsize, mul_pow] at hy
      simp only [EnergyTest.rate, Pi.zero_apply, inner_zero_left]
      linarith only [hy])
  rw [zero_mul, zero_mul, zero_add, EnergyTest.kinetic, EnergyTest.kinetic,
    eLpNorm_congr_ae hinit] at he
  exact he

/-- One gradient witness on the whole prefix and the tested estimate
for every earlier time, including the endpoint. No equation for v is used. -/
theorem response_energy (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hv : Background (exterior K a) E h v)
    (test : EnergyTest.Testing K) (hr : Response (exterior K a) h v f R)
    (hT : 0 < T) (hx : Prefix (exterior K a) R T x) :
    let Ω := exterior K a
    ∃ G, EnergyTest.Admissible Ω T (R x) G ∧ ∀ s ∈ Icc 0 T,
      EnergyTest.kinetic Ω (R x) s + stressMass Ω G s ≤
        eLpNorm f 2 (dx Ω) ^ 2 + StressEstimate.interaction Ω v (R x) s := by
  let Ω := exterior K a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hΩ := Tested.measurable_exterior hK a
  have hv4 := background_four hΩ hE hh hv hT
  have hw := hr.energy x hx.1 T hT
  have hw4 := energy_memLp_four hΩ hw
  have hu4 : MemLp (Function.uncurry (v + R x)) 4 (slab Ω 0 T) := hv4.add hw4
  obtain ⟨hm, hsup, G, hG, htr⟩ := hw
  have had : EnergyTest.Admissible Ω T (R x) G :=
    ⟨hm, hsup, hG, htr, fun r hr' => hr.sol x hx.1 r hr'.1,
      fun g hg => ((hr.weak x hx.1).2 g hg).mono Icc_subset_Ici_self⟩
  have hbal := response_balance ha hh test hr hT hx.1 hv4 had
  have hc := transport_vanishes hΩ hE hv had
  refine ⟨G, had, fun s hs => reduced_estimate had (hr.initial x hx.1) hs ?_⟩
  have ht : volume.restrict (Ioo 0 s) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo_right hs.2)
  have hμ : slab Ω 0 s ≤ slab Ω 0 T := Measure.prod_mono ht le_rfl
  exact reduce_balance (ae_mono hμ hx.2) (hu4.mono_measure hμ) (hw4.mono_measure hμ)
    (hG.mono_measure hμ) (ae_mono ht hc) (hbal s hs)

end Finn.Continuation
