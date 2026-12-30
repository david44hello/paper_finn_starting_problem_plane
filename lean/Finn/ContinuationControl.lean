-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.Continuation
public import Finn.EnergyUniqueInterval

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation

open EnergyUnique

/-! Section 6. The difference of two responses starts from zero. Its
energy on the entire time interval is controlled by the stress difference,
which only sees the part of the interval where the trials can differ. -/

variable {K Ω : Set Plane} {a s t : ℝ} {E f : Field} {h : Speed}
  {v x y z : Flow} {F G : Stress} {R : Flow → Flow}

/-- Removing the prescribed lift leaves a locally L⁴ background. -/
private theorem control_background_loc (hΩ : MeasurableSet Ω) (hE : Lift E) (hh : Start h)
    (hv : InitialPerturb.Background Ω E h v) : Loc Ω v := by
  intro t ht
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have he : MemLp E 4 (dx Ω) := (Tested.lift_memLp hE).restrict Ω
  have hl : MemLp (fun p : ℝ × Plane => h p.1 • E p.2) 4 (slab Ω 0 t) := by
    refine (he.comp_snd (volume.restrict (Ioo (0 : ℝ) t))).of_le
      (((hh.1.comp continuous_fst).smul (hE.1.continuous.comp continuous_snd)).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    have hp := ShiftDrift.start_range hh p.1
    change ‖h p.1 • E p.2‖ ≤ ‖E p.2‖
    rw [norm_smul, Real.norm_of_nonneg hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  simpa only [Function.uncurry, Pi.sub_def, Pi.add_apply, Pi.smul_apply, add_sub_cancel_right]
    using! (energy_memLp_four hΩ (hv.energy t ht)).sub hl

private theorem quadratic_mem {μ : Measure (ℝ × Plane)}
    (hx : MemLp (Function.uncurry x) 4 μ) :
    MemLp (Function.uncurry (negativeProduct x x)) 2 μ := by
  have := four_four
  exact memLp_pi_iff.mpr fun i => ((hx.eval_piLp i).smul (r := 2) hx).neg

private theorem stress_sub (v x y : Flow) :
    nonlinearStress v x - nonlinearStress v y = forcing (v + x) (v + y) := by
  rw [forcing, ← InitialPerturb.stress_add, ← InitialPerturb.stress_add,
    add_sub_add_left_eq_sub]

private theorem slab_split (Ω : Set Plane) (hs : 0 ≤ s) (hst : s ≤ t) :
    slab Ω 0 t = slab Ω 0 s + slab Ω s t := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  simp only [slab, restrict_Ioo_eq_restrict_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hs hst,
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Measure.add_prod]

/-- The prefix contributes zero even when agreement holds only almost
everywhere in space-time. The time slice at the join has zero measure. -/
private theorem mass_after (hs : 0 ≤ s) (hst : s < t) (he : EqTo Ω s x y)
    (hf : MemLp (Function.uncurry (forcing (v + x) (v + y))) 2 (slab Ω 0 t)) :
    stressMass Ω (forcing (v + x) (v + y)) t =
      eLpNorm (magnitude (forcing (v + x) (v + y))) 2 (slab Ω s t) ^ 2 := by
  have hm := magnitude_measurable hf
  have hz : (∫⁻ p, ‖magnitude (forcing (v + x) (v + y)) p‖ₑ ^ 2 ∂slab Ω 0 s) = 0 := by
    rw [← lintegral_zero (μ := slab Ω 0 s)]
    refine lintegral_congr_ae ?_
    unfold EqTo at he
    filter_upwards [he] with p hp
    change x p.1 p.2 = y p.1 p.2 at hp
    simp [magnitude, forcing, negativeProduct, tensor, matrixSize, hp]
  rw [stressMass_eq_norm hf, norm_two_sq hm,
    norm_two_sq (hm.mono_measure (DualMild.time_mono Ω hs t)),
    slab_split Ω hs hst.le, lintegral_add_measure, hz, zero_add]

private theorem weight_bound {μ : Measure (ℝ × Plane)}
    (hx : MemLp (Function.uncurry x) 4 μ) (hy : MemLp (Function.uncurry y) 4 μ) :
    eLpNorm (weight x y) 4 μ ≤ eLpNorm (Function.uncurry x) 4 μ +
      eLpNorm (Function.uncurry y) 4 μ := by
  rw [← eLpNorm_norm _ hx.aestronglyMeasurable, ← eLpNorm_norm _ hy.aestronglyMeasurable]
  exact eLpNorm_add_le (by norm_num)

private theorem force_bound {μ : Measure (ℝ × Plane)}
    (hx : MemLp (Function.uncurry x) 4 μ) (hy : MemLp (Function.uncurry y) 4 μ)
    (hf : MemLp (Function.uncurry (forcing x y)) 2 μ) :
    eLpNorm (magnitude (forcing x y)) 2 μ ≤
      (eLpNorm (Function.uncurry x) 4 μ + eLpNorm (Function.uncurry y) 4 μ) *
        eLpNorm (Function.uncurry (x - y)) 4 μ := by
  have := four_four
  refine le_trans ?_ (mul_le_mul_left (weight_bound hx hy) _)
  refine le_trans ?_ (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := weight x y)
    (f := Function.uncurry (x - y)) (r := 2) (by norm_num))
  refine eLpNorm_mono (magnitude_measurable hf) fun p => ?_
  change ‖magnitude (forcing x y) p‖ ≤ ‖weight x y p • Function.uncurry (x - y) p‖
  rw [Real.norm_of_nonneg (show 0 ≤ magnitude (forcing x y) p from
    Real.sqrt_nonneg _), norm_smul, Real.norm_of_nonneg (show 0 ≤ weight x y p by
      unfold weight; positivity)]
  exact force_pointwise x y p

/-- Hölder on the later slab bounds the full stress mass. The two mixed
terms contribute two copies of the background norm. -/
private theorem stress_bound (hv : Loc Ω v) (hx : Loc Ω x) (hy : Loc Ω y)
    (hs : 0 ≤ s) (hst : s < t) (he : EqTo Ω s x y) :
    MemLp (Function.uncurry (forcing (v + x) (v + y))) 2 (slab Ω 0 t) ∧
    stressMass Ω (forcing (v + x) (v + y)) t ≤
      (2 * (N Ω s t v + N Ω s t x + N Ω s t y) * N Ω s t (x - y)) ^ 2 := by
  have ht := hs.trans_lt hst
  have h₁ : MemLp (Function.uncurry (v + x)) 4 (slab Ω 0 t) := (hv t ht).add (hx t ht)
  have h₂ : MemLp (Function.uncurry (v + y)) 4 (slab Ω 0 t) := (hv t ht).add (hy t ht)
  have hf : MemLp (Function.uncurry (forcing (v + x) (v + y))) 2 (slab Ω 0 t) :=
    (quadratic_mem h₁).sub (quadratic_mem h₂)
  refine ⟨hf, ?_⟩
  rw [mass_after hs hst he hf]
  have hm := DualMild.time_mono Ω hs t
  have hb := force_bound (h₁.mono_measure hm) (h₂.mono_measure hm) (hf.mono_measure hm)
  rw [add_sub_add_left_eq_sub] at hb
  refine pow_le_pow_left₀ bot_le (hb.trans (mul_le_mul_left ?_ _)) 2
  rw [two_mul]
  refine add_le_add ?_ ?_
  · exact (eLpNorm_add_le (f := Function.uncurry v) (g := Function.uncurry x)
      (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans le_self_add
  · exact (eLpNorm_add_le (f := Function.uncurry v) (g := Function.uncurry y)
      (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans (add_le_add le_self_add le_rfl)

private theorem admissible_sub (hr : Response Ω h v f R) (hx : Loc Ω x) (hy : Loc Ω y)
    (ht : 0 < t) : ∃ G, EnergyTest.Admissible Ω t (R x - R y) G := by
  obtain ⟨hm, hb, G, hg, hz⟩ :=
    energy_sub (hr.energy x hx t ht) (hr.energy y hy t ht)
  have hw := continuous_sub (hr.weak x hx) (hr.weak y hy)
  refine ⟨G, hm, hb, hg, hz, ?_, fun w hw' => (hw.2 w hw').mono Icc_subset_Ici_self⟩
  intro r hrt
  have dx' : Datum Ω (R x r) := ⟨(hr.weak x hx).1 r hrt.1, hr.sol x hx r hrt.1⟩
  have dy' : Datum Ω (R y r) := ⟨(hr.weak y hy).1 r hrt.1, hr.sol y hy r hrt.1⟩
  simpa only [Pi.sub_apply, neg_one_smul, ← sub_eq_add_neg] using!
    Lift.solenoidal_add_smul dx' dy' (-1)

/-- Test the zero-data equation at every intermediate time. Both kinetic
energy and total dissipation are bounded by the full L² stress mass. -/
private theorem energy_bound (test : EnergyTest.Testing K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hh : Start h) (ht : 0 < t) (hz : EnergyTest.Admissible (exterior K a) t z G)
    (hi : z 0 =ᵐ[dx (exterior K a)] 0)
    (hf : MemLp (Function.uncurry F) 2 (slab (exterior K a) 0 t))
    (hm : Momentum (exterior K a) (Ioo 0 t) h z F) :
    ∀ r ∈ Icc 0 t, eLpNorm (z r) 2 (dx (exterior K a)) ^ 2 +
      stressMass (exterior K a) G r ≤ stressMass (exterior K a) F t := by
  have hd (r : ℝ) : |h r| ≤ 1 := by
    have hh' := ShiftDrift.start_range hh r
    rw [abs_of_nonneg hh'.1]
    exact hh'.2
  have he := test a ha t ht h hh.1.measurable hd z 0 F G hz MemLp.zero hf
    (EnergyTest.forced_of_momentum hm)
  intro r hr
  have hb := EnergyTest.tested_bound hz hr (he r hr) (c := 0) ENNReal.zero_ne_top
    (fun u p => ENNReal.ofReal (matrixSize (F u p) ^ 2)) (by
      intro u p
      rw [zero_mul, zero_add]
      apply ENNReal.ofReal_le_ofReal
      simp only [EnergyTest.rate, Pi.zero_apply, inner_zero_left]
      linarith only [EnergyTest.young_pair (F u p) (G u p)])
  rw [zero_mul, zero_mul, zero_add, EnergyTest.kinetic, EnergyTest.kinetic,
    eLpNorm_congr_ae hi, eLpNorm_zero, zero_pow two_ne_zero, zero_add] at hb
  exact hb.trans (lintegral_mono_set (Ioo_subset_Ioo_right hr.2))

private theorem four_bound (hΩ : MeasurableSet Ω) (ht : 0 < t)
    (hz : EnergyTest.Admissible Ω t z G)
    (hf : MemLp (Function.uncurry F) 2 (slab Ω 0 t))
    (hb : ∀ r ∈ Icc 0 t, eLpNorm (z r) 2 (dx Ω) ^ 2 + stressMass Ω G r ≤ stressMass Ω F t) :
    N Ω 0 t z ^ 4 ≤ ladyConstant ^ 2 * stressMass Ω F t ^ 2 := by
  have hd := (gradient_le_mass hz.grad).trans
    (le_add_self.trans (hb t ⟨ht.le, le_rfl⟩))
  rw [sq (stressMass Ω F t), ← mul_assoc]
  exact (lady_spacetime hΩ hz.meas hz.grad hz.trace (stressMass_lt_top hf)
    fun r hr => le_self_add.trans (hb r hr)).trans (mul_le_mul_right hd _)

private theorem unsquare {A B : ℝ≥0∞} (h : A ^ 2 ≤ B ^ 2) : A ≤ B := by
  rwa [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.rpow_two, ENNReal.rpow_two]

private theorem combine_bounds {A B M : ℝ≥0∞}
    (hA : A ^ 4 ≤ ladyConstant ^ 2 * M ^ 2) (hM : M ≤ B ^ 2) :
    A ≤ ENNReal.ofReal (Real.sqrt (1 + ladyConstant.toReal)) * B := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← mul_pow] at hA
  apply unsquare
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal ladyConstant_lt_top.ne]
  exact (unsquare hA).trans (mul_le_mul' le_add_self hM)

/-- The difference estimate only needs local L⁴ for the background.
The common initial trace cancels before applying the energy test. -/
theorem control_of_loc (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hh : Start h) (hv : Loc (exterior K a) v) (test : EnergyTest.Testing K)
    (hr : Response (exterior K a) h v f R) : Control (exterior K a) v R := by
  refine ⟨Real.sqrt (1 + ladyConstant.toReal) * 2, by positivity, ?_⟩
  intro s t hs hst x y hx hy he
  have ht := hs.trans_lt hst
  obtain ⟨G, hz⟩ := admissible_sub hr hx hy ht
  have hi : (R x - R y) 0 =ᵐ[dx (exterior K a)] 0 := by
    filter_upwards [hr.initial x hx, hr.initial y hy] with p hp hq
    exact sub_eq_zero.mpr (hp.trans hq.symm)
  have hm := momentum_sub (T := t) (hr.momentum x hx) (hr.momentum y hy)
  rw [stress_sub] at hm
  obtain ⟨hf, hmass⟩ := stress_bound hv hx hy hs hst he
  have hb := energy_bound test ha hh ht hz hi hf hm
  have hl := four_bound (Tested.measurable_exterior hK a) ht hz hf hb
  simpa only [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_ofNat, mul_assoc]
    using combine_bounds hl hmass

/-- Global control with a single constant independent of the time horizon,
body, scale, speed, background and datum. -/
theorem control (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hE : Lift E) (hh : Start h)
    (hv : InitialPerturb.Background (exterior K a) E h v) (_hf : Datum (exterior K a) f)
    (test : EnergyTest.Testing K) (hr : Response (exterior K a) h v f R) :
    Control (exterior K a) v R :=
  control_of_loc hK ha hh
    (control_background_loc (Tested.measurable_exterior hK a) hE hh hv) test hr

end Finn.Continuation
