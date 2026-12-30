-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.Continuation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation

open EnergyTest VolterraJoint

/-! Section 6. Keep the initial orbit fixed while varying the trial
velocity in the three tensor products. Only local space-time L⁴
integrability of the background enters the stress calculation. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a k : ℝ} {E f g : Field} {h : Speed} {u v x : Flow} {G : Stress}

/-- Use only joint measurability of the lifted field and the spatial
L⁴ bound on the background itself. -/
theorem loc_of_background (hE : Lift E) (hh : Start h)
    (hv : InitialPerturb.Background Ω E h v) : Loc Ω v := by
  intro k hk
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hj : AEStronglyMeasurable (Function.uncurry v) (slab Ω 0 k) := by
    have hw : Continuous (fun p : ℝ × Plane => h p.1 • E p.2) :=
      (hh.1.comp continuous_fst).smul (hE.1.continuous.comp continuous_snd)
    simpa only [Function.uncurry, Pi.sub_def, Pi.add_apply, Pi.smul_apply,
      add_sub_cancel_right] using! (hv.energy k hk).1.sub hw.aestronglyMeasurable
  let B := ⨆ t ≥ (0 : ℝ), eLpNorm (v t) 4 (dx Ω)
  have hb : N Ω 0 k v ^ 4 ≤ B ^ 4 * volume (Ioo 0 k) := by
    rw [N, EnergyUnique.norm_four_pow hj, lintegral_prod _ (hj.eNorm.pow_const (4 : ℕ)),
      ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hj.prodMk_left] with t ht hm
    change AEStronglyMeasurable (v t) (dx Ω) at hm
    change (∫⁻ y, ‖v t y‖ₑ ^ 4 ∂dx Ω) ≤ B ^ 4
    rw [← EnergyUnique.norm_four_pow hm]
    have htB : eLpNorm (v t) 4 (dx Ω) ≤ B := le_iSup₂_of_le t ht.1.le le_rfl
    exact pow_le_pow_left₀ bot_le htB 4
  have hf := hb.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hv.four)
    (by simp [Real.volume_Ioo]))
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4:ℝ≥0∞) ≠ 0)).mpr
    (lt_top_iff_ne_top.mpr fun he => ?_)
  unfold N at hf
  rw [he] at hf
  norm_num at hf

/-- Hölder on each time slab, column by column. -/
theorem trial_stress_mem (hv : Loc Ω v) (hx : Loc Ω x) (hk : 0 < k) :
    MemLp (Function.uncurry (nonlinearStress v x)) 2 (slab Ω 0 k) := by
  have := EnergyUnique.four_four
  have hv' := hv k hk
  have hx' := hx k hk
  refine memLp_pi_iff.mpr fun i => ?_
  exact (((hx'.eval_piLp i).smul (r := 2) hv').neg.sub
    ((hv'.eval_piLp i).smul (r := 2) hx')).sub ((hx'.eval_piLp i).smul (r := 2) hx')

/-- The same homogeneous solution supplies the initial trace for every
trial field. All dependence on the trial field goes into a problem
with zero initial data and zero body force. -/
theorem exists_response_of_homogeneous (hs : LiftMild.Solver K)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hv : Loc (exterior K a) v)
    (hu : WeakContinuous (exterior K a) u) (hi : u 0 =ᵐ[dx (exterior K a)] f)
    (hd : ∀ t ≥ 0, Solenoidal (exterior K a) (u t))
    (he : ∀ k > 0, EnergyClass (exterior K a) u k)
    (hm : Momentum (exterior K a) (Ioi 0) h u 0) :
    ∃ R, Response (exterior K a) h v f R := by
  let Ω := exterior K a
  have hex (x : Flow) (hx : Loc Ω x) :
      ∃ z, LiftMild.Regular Ω z ∧ Momentum Ω (Ioi 0) h z (nonlinearStress v x) := by
    obtain ⟨z,hz,hw⟩ := hs a ha h hh 0 (nonlinearStress v x) (fun _ _ => MemLp.zero)
      (fun _ hk => trial_stress_mem hv hx hk)
    refine ⟨z,hz,fun φ hφ => ?_⟩
    have hw' := hw φ hφ
    unfold LiftMild.Work density at hw'
    simpa only [Pi.zero_apply, inner_zero_left, add_zero] using hw'
  choose! z hz hw using hex
  refine ⟨fun x => u + z x, fun x hx => InitialPerturb.continuous_add hu (hz x hx).weak,
    fun x hx => ?_, fun x hx t ht => ?_, fun x hx k hk =>
      InitialPerturb.energy_add (he k hk) ((hz x hx).energy k hk), fun x hx => ?_⟩
  · simpa only [Pi.add_apply, (hz x hx).rest 0 le_rfl, add_zero] using hi
  · have hu' : Datum Ω (u t) := ⟨hu.1 t ht, hd t ht⟩
    simpa only [Pi.add_apply, one_smul] using
      Lift.solenoidal_add_smul hu' ((hz x hx).datum t) 1
  · simpa only [zero_add] using InitialPerturb.momentum_add hm (hw x hx)

/-! For smooth initial data the divergence form of the Volterra formula
applies. Compare the orbit to the variational Stokes solution driven by
its own first column. This identifies the weak equation on the very
representative used in the energy theorem. -/

private theorem load_pair (A : Operators K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    {s : ℝ} (hs : s < k) (hf : MemLp f 2 (dx (exterior K a)))
    (he : v s =ᵐ[dx (exterior K a)] f) (hg : MemLp g 2 (dx (exterior K a))) :
    pairing (exterior K a) (T.divergence a 0 k s (load h 0 v s)) g =
      -h s * pairing (exterior K a) (T.divergence a 0 k s (Window.column f)) g := by
  have hF := (Window.column_size _ _ _ hf).1
  have hD := hF.const_smul (-h s)
  have he' : load h 0 v s =ᵐ[dx (exterior K a)] (-h s) • Window.column f := by
    filter_upwards [he] with y hy
    simp only [load, zero_add, Pi.smul_apply, Window.column, hy]
  rw [← ReverseFlow.divergence_smul A.window A.dual ha hs hF hg]
  have hd := (A.dual a ha 0 AnnulusBuild.zero_speed s k hs 2 le_rfl 2 le_rfl g
    (by norm_num [Real.conjExponent]; exact hg)).2
  rw [ENNReal.ofReal_ofNat] at hd
  have hi {F : Force} (hm : MemLp F 2 (dx (exterior K a))) :=
    inner_integrable (Tested.divergence_mem A.window ha AnnulusBuild.zero_speed hs hm) hg
  have hm := hD.ae_eq he'.symm
  rw [hd _ hm (hi hm), hd _ hD (hi hD)]
  congr 1
  apply integral_congr_ae
  filter_upwards [he'] with y hy
  rw [hy]

private theorem smooth_identify (A : Operators K T P) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : DualMild.Probe (exterior K a) f) (hv : Orbit K T a h 0 f v G)
    (hk : 0 < k) (h0 : u 0 = f) (hu : ∃ H, Admissible (exterior K a) k u H)
    (hl : MemLp (Function.uncurry (load h 0 v)) 2 (cylinder (exterior K a) k))
    (he : Forced (exterior K a) k 0 u 0 (load h 0 v)) :
    u k =ᵐ[dx (exterior K a)] v k := by
  let Ω := exterior K a
  have : IsLocallyFiniteMeasure (dx Ω) := by unfold Ω dx; infer_instance
  have hd := Geometry.datum_of_smoothTest hf.1 hf.2
  have ht (s : ℝ) (hs : 0 < s) : v s =ᵐ[dx Ω] T.forward a h s 0 f := by
    simpa only [add_zero] using hv.velocity s hs
  have h2 (s : ℝ) (hs : 0 < s) := (A.mem ha hh hd hv hs.le).ae_eq (ht s hs)
  have h4 : MemLp f 4 (dx Ω) :=
    (hf.1.1.continuous.memLp_of_hasCompactSupport (μ := volume) hf.1.2.1).restrict _
  have hU := hu.choose_spec.mem (right_mem_Icc.mpr hk.le)
  apply Holder.ae_of_tests (VolterraBridge.open_domain A.body a)
    (hU.locallyIntegrable (by norm_num)) ((A.mem ha hh hd hv hk.le).locallyIntegrable (by norm_num))
  intro g hg
  have hg1 : MemLp g 1 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  have hg2 := DualMild.smooth_mem hg
  have hu' := (hm a ha k hk u _ hu hl he g hg).2
  have H := (A.formulas false a ha h hh 0 k hk 4 (by norm_num) f
    ⟨by simpa using h4,hd.2⟩).2 (by norm_num)
  simp only [Window.flow, Window.signedSpeed, Bool.false_eq_true, ↓reduceIte, zero_add] at H
  rw [hu', h0, VolterraBridge.congr_left (ht k hk), (H g hg1 (inner_integrable (h2 k hk) hg2)).2]
  congr 1
  rw [← (DualMild.reflect_measure k).integral_comp (measurableEmbedding_subLeft k)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hs' := sub_pos.mpr hs.2
  exact load_pair A ha (sub_lt_self k hs.1) (h2 _ hs') (ht _ hs') hg2

private theorem smooth_momentum (A : Operators K T P) (test : Testing K)
    (hz : ReverseFlow.ZeroSolver K) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : DualMild.Probe (exterior K a) f) (hv : Orbit K T a h 0 f v G)
    (hk : 0 < k) : Momentum (exterior K a) (Ioo 0 k) h v 0 := by
  let d : Speed := fun s => h (-s)
  have hd : MeasurableSpeed d := ⟨hh.1.comp measurable_id.neg, fun _ => hh.2 _⟩
  have hl (s : ℝ) (hs : 0 < s) :
      MemLp (Function.uncurry (load h 0 v)) 2 (cylinder (exterior K a) s) := by
    have had := (smooth_energy A test hz hm ha hh hf hv hs).1
    have eq : load h 0 v = -ReverseFlow.load d 0 v := by
      funext t
      simp [load, ReverseFlow.load, d]
    rw [eq]
    exact (ReverseFlow.load_mem hd 0 (DualMild.admissible_mem had)).neg
  obtain ⟨u,h0,hu⟩ := ReverseFlow.stokes_solution hz ha hf.1 hf.2 hl
  obtain ⟨⟨H,hH⟩,he⟩ := hu k hk
  have heq := ReverseFlow.product_eq hH.meas hv.meas.aestronglyMeasurable
    (fun s hs => smooth_identify A hm ha hh hf hv hs.1 h0 (hu s hs.1).1
      (hl s hs.1) (hu s hs.1).2)
  have hload : load h 0 v = ReverseFlow.load (-d) 0 v := by
    funext t
    simp [load, ReverseFlow.load, d]
  rw [hload] at he
  have hr : reversed (-d) 0 = h := by funext t; simp [reversed, d]
  rw [← hr]
  exact ReverseFlow.momentum he heq

/-- Fubini on the finite time slab. The support of the differentiated
test also gives integrability on the full time axis. -/
private theorem probe_integral {φ : Flow} (hv : Admissible Ω k v G)
    (hp : MildWeak.Probe Ω (Ioo 0 k) φ) :
    let w := fun p : ℝ × Plane => inner ℝ (v p.1 p.2) (φ p.1 p.2)
    Integrable w (volume.prod (dx Ω)) ∧
    IntegrableOn (fun t => pairing Ω (v t) (φ t)) (Ioo 0 k) ∧
    (∫ p, w p ∂volume.prod (dx Ω)) = ∫ t in Ioo 0 k, pairing Ω (v t) (φ t) := by
  intro w
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hφ : MemLp (Function.uncurry φ) 2 (cylinder Ω k) := by
    rw [EnergyTest.cylinder, dx, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hp.cont.memLp_of_hasCompactSupport hp.compact).restrict _
  have hi : Integrable w (cylinder Ω k) := inner_integrable (DualMild.admissible_mem hv) hφ
  have hs : Function.support w ⊆ Ioo 0 k ×ˢ univ := by
    intro p hne
    refine ⟨?_, mem_univ _⟩
    by_contra ht
    apply hne
    simp [w, hp.zero ht]
  refine ⟨?_, hi.integral_prod_left, ?_⟩
  · unfold EnergyTest.cylinder at hi
    rw [Measure.restrict_prod_eq_prod_univ] at hi
    exact (integrableOn_iff_integrable_of_support_subset hs).mp hi
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (Function.support_subset_iff'.mp hs),
      ← Measure.restrict_prod_eq_prod_univ]
    exact integral_prod w hi

/-- On a slab of length k the tested residual is at most k times the
uniform L² error times the uniform L² norm of the adjoint test. -/
private theorem momentum_limit {U : ℕ → Flow} {D : ℕ → Stress} {d : ℕ → ℝ≥0∞}
    (hh : Continuous h) (hv : Admissible Ω k v G)
    (hu : ∀ n, Admissible Ω k (U n) (D n))
    (hm : ∀ n, Momentum Ω (Ioo 0 k) h (U n) 0)
    (hl : Tendsto d atTop (𝓝 0))
    (hd : ∀ n, ∀ t ∈ Icc 0 k, eLpNorm (U n t - v t) 2 (dx Ω) ≤ d n) :
    Momentum Ω (Ioo 0 k) h v 0 := by
  intro φ hφ
  have hp := (MildWeak.smooth_of_test hφ).adj hh
  obtain ⟨hi,hq,he⟩ := probe_integral hv hp
  simp only [Pi.zero_apply, pair, inner_zero_left, Finset.sum_const_zero, sub_zero]
  refine ⟨hi, he.trans ?_⟩
  obtain ⟨B,hB,hbound⟩ := hp.uniform 2
  have hfin : volume (Ioo 0 k) ≠ ⊤ := by simp [Real.volume_Ioo]
  have ht := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const hl (.inr hB.ne)) (.inr hfin)
  simp only [zero_mul] at ht
  refine eNorm_eq_zero.mp (le_bot_iff.mp (ge_of_tendsto' ht fun n => ?_))
  obtain ⟨_,hn,en⟩ := probe_integral (hu n) hp
  have ez : (∫ t in Ioo 0 k, pairing Ω (U n t) (MildWeak.adj h φ t)) = 0 := by
    rw [← en]
    simpa only [MildWeak.adj, MildWeak.time, Pi.zero_apply, pair, inner_zero_left,
      Finset.sum_const_zero, sub_zero]
      using (hm n φ hφ).2
  have hdiff := integral_sub hn hq
  rw [ez, zero_sub] at hdiff
  rw [← eNorm_neg, ← hdiff, ← setLIntegral_const]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hs := Ioo_subset_Icc_self ht
  have h1 := (hu n).mem hs
  have h2 := hv.mem hs
  have h3 := hp.mem 2 t
  rw [← pairing_sub h1 h2 h3]
  have hb := Window.pairing_le (Ω := Ω) (f := U n t - v t) (g := MildWeak.adj h φ t)
    (show Real.HolderConjugate 2 2 by constructor <;> norm_num)
    (by simpa using h1.sub h2) (by simpa using h3.eLpNorm_lt_top)
  norm_num only [ENNReal.ofReal_ofNat] at hb
  exact hb.trans (mul_le_mul' (hd n t hs) (hbound t))

/-- The joint forward orbit solves the homogeneous momentum equation
for arbitrary solenoidal L² initial data. No differential law for the forward
evolution at nonzero drift is assumed. -/
theorem orbit_momentum (A : Operators K T P) (test : Testing K)
    (hz : ReverseFlow.ZeroSolver K) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hd : DualMild.Density (exterior K a))
    (hc : Continuous h) (hh : MeasurableSpeed h)
    (hf : Datum (exterior K a) f) (hv : Orbit K T a h 0 f v G) :
    Momentum (exterior K a) (Ioi 0) h v 0 := by
  obtain ⟨q,hq,hl⟩ := hd f hf
  have hdata (n : ℕ) := Geometry.datum_of_smoothTest (hq n).1 (hq n).2
  have hex (n : ℕ) : ∃ w H, Orbit K T a h 0 (q n) w H := by
    obtain ⟨V,B,_,_,he⟩ := A.orbits ha hh (hdata n)
    exact ⟨_,_,he 0⟩
  choose U D hU using hex
  intro φ hφ
  obtain ⟨k,hk,hφ'⟩ := LiftMild.window_pos hφ
  obtain ⟨d,hd₀,herr⟩ := uniform_errors A ha hh hd hf hv hdata hU hl hk
  exact momentum_limit hc (energy A test hz hm ha hd hh hf hv hk).1
    (fun n => (smooth_energy A test hz hm ha hh (hq n) (hU n) hk).1)
    (fun n => smooth_momentum A test hz hm ha hh (hq n) (hU n) hk) hd₀ herr φ hφ'

/-- For the response construction the background can be any locally
L⁴ velocity. The density assumption concerns just the given domain. -/
theorem exists_response_of_loc (A : Operators K T P) (test : Testing K)
    (hs : LiftMild.Solver K) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hd : DualMild.Density (exterior K a))
    (hc : Continuous h) (hh : MeasurableSpeed h) (hv : Loc (exterior K a) v)
    (hf : Datum (exterior K a) f) : ∃ R, Response (exterior K a) h v f R := by
  obtain ⟨V,D,_,_,horbit⟩ := A.orbits ha hh hf
  have hz := ReverseFlow.zeroSolver hs
  have hu (k : ℝ) (hk : 0 < k) := (energy A test hz hm ha hd hh hf (horbit 0) hk).1
  refine exists_response_of_homogeneous hs ha hh hv ?_ (horbit 0).initial ?_ ?_
    (orbit_momentum A test hz hm ha hd hc hh hf (horbit 0))
  · refine ⟨fun _ ht => A.mem ha hh hf (horbit 0) ht, ?_⟩
    intro g hg t ht
    have ht' : 0 ≤ t := ht
    have hk := ht'.trans_lt (lt_add_one t)
    apply ((hu _ hk).weak g hg t ⟨ht', (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (lt_add_one t)))
  · intro t ht
    exact (hu (t+1) (by positivity)).sol t ⟨ht,(lt_add_one t).le⟩
  · intro k hk
    exact ⟨(hu k hk).meas, (hu k hk).bounded, _, (hu k hk).grad, (hu k hk).trace⟩

/-- Linear response for the three-term disturbance stress of Section 6.
The body condition is included in the Volterra operators. -/
theorem exists_response (A : Operators K T P) (test : Testing K)
    (hs : LiftMild.Solver K) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hd : DualMild.Density (exterior K a))
    (hE : Lift E) (hh : Start h) (hv : InitialPerturb.Background (exterior K a) E h v)
    (hf : Datum (exterior K a) f) : ∃ R, Response (exterior K a) h v f R :=
  exists_response_of_loc A test hs hm ha hd hh.1 ⟨hh.1.measurable, ShiftDrift.start_range hh⟩
    (loc_of_background hE hh hv) hf

end Finn.Continuation
