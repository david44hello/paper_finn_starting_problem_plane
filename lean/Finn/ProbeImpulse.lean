-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.VolterraJointSmooth
public import Finn.LiftMildEnergy
public import Finn.CutoffDensity
public import Finn.FreeLiftDerivative
public import Finn.Smoothing
public import Finn.DotHolder

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ProbeImpulse

open Weak Tested

/-! Short lags in the projected lift term of (9). We test the impulse on
its own clock, so the starting time may precede zero. The comparison on
fixed punctured tests uses Lemma 3 on a window of length one. -/

variable {K : Set Plane} {T : Evolution} {P : Window.Projection}
  {E f g : Field} {a s b : ℝ} {h : Speed}

/-- Sharp contraction for an impulse started at any real time. -/
theorem contraction (hp : LiftMild.ProjectedRegular K T) (ht : EnergyTest.Testing K)
    (hl : MildWeak.Laws K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hc : Continuous h) (hh : MeasurableSpeed h) (hs : s < b)
    (hf : MemLp f 2 (dx (exterior K a))) :
    eLpNorm (T.projected a h b s f) 2 (dx (exterior K a)) ≤
      eLpNorm f 2 (dx (exterior K a)) := by
  obtain ⟨V,G,_,_,ho⟩ := hp a ha h hc hh f hf
  obtain ⟨hu,hi,he⟩ := ho s
  have hk := sub_pos.mpr hs
  have hm : MeasurableSpeed (LiftMild.speedAt h s) :=
    ⟨hh.1.comp (measurable_id.add measurable_const),fun _ => hh.2 _⟩
  have hF := LiftMild.projected_forced hl ha hc hh hf hk (hu _ hk) he
  have hB := LiftMild.tested_orbit ht ha hm hk (hu _ hk) hF
  have heq := he (b-s) hk
  rw [sub_add_cancel] at heq
  rw [← eLpNorm_congr_ae heq, ← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2),
    ENNReal.rpow_two, ENNReal.rpow_two]
  exact (le_self_add.trans hB).trans (pow_le_pow_left₀ bot_le hi 2)

private theorem scale_le {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (f : Field) (p : ℝ≥0∞) :
    eLpNorm (c • f) p volume ≤ eLpNorm f p volume := by
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc.1]
  exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr hc.2)

/-- For a contraction, the pairing against the lift alone controls the
whole squared distance, even when the amplitude varies with the sample. -/
private theorem gap {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hg : MemLp g 2 volume)
    (hb : eLpNorm f 2 volume ≤ eLpNorm (c • g) 2 volume) :
    (eLpNorm (f - c • g) 2 volume).toReal ^ 2 ≤ 2 * |dot (f - c • g) g| := by
  have he := hg.const_smul c
  have hf := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hb.trans_lt he.eLpNorm_lt_top)
  have hn : ‖hf.toLp f‖ ≤ ‖he.toLp (c • g)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono he.eLpNorm_ne_top hb
  have hi : inner ℝ (hf.toLp f - he.toLp (c • g)) (he.toLp (c • g)) =
      c * dot (f - c • g) g := by
    rw [← MemLp.toLp_sub hf he, L2.inner_def, dot, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(hf.sub he).coeFn_toLp, he.coeFn_toLp] with y hy hy'
    rw [hy, hy', Pi.smul_apply, real_inner_smul_right]
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hi
  have hm : |c * dot (f - c • g) g| ≤ |dot (f - c • g) g| := by
    rw [abs_mul, abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  rw [← Lp.norm_toLp _ (hf.sub he), MemLp.toLp_sub hf he, norm_sub_sq_real]
  linarith only [hi, (neg_le_abs _).trans hm, pow_le_pow_left₀ (norm_nonneg _) hn 2]

/-- The free pairing is Lipschitz up to the terminal time with a constant
independent of the speed and of both endpoints. -/
theorem free_estimate (hE : Lift E) (hg : test g) (hc : Continuous h)
    (hh : MeasurableSpeed h) (hs : s < b) :
    |dot E (freeAdjoint h b (b-s) g) - dot E g| ≤
      (eLpNorm (Dx 0 E) 2 volume + eLpNorm (lap E) 2 volume).toReal *
        (eLpNorm g 2 volume).toReal * (b-s) := by
  let F := fun x => dot E (freeAdjoint h b (b-x) g)
  let D := fun x => dot (h x • Dx 0 E - lap E) (freeAdjoint h b (b-x) g)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F D hs
    (FreeLift.continuous_pairing hc hE hg s b)
    (fun _ hx => FreeLift.pairing_deriv hE hc hg hx.2)
  have h0 : F b = dot E g := by
    unfold F
    rw [show freeAdjoint h b (b-b) g = g by ext; simp [freeAdjoint]]
  rw [abs_sub_comm, ← h0, show dot E (freeAdjoint h b (b-s) g) = F s from rfl,
    ← (eq_div_iff (sub_pos.mpr hs).ne').mp he, abs_mul, abs_of_pos (sub_pos.mpr hs)]
  apply mul_le_mul_of_nonneg_right _ (sub_pos.mpr hs).le
  have hd := dx_memLp (p := 2) hE
  have hl := lap_memLp (p := 2) hE
  have hm : MemLp g 2 volume := hg.1.1.continuous.memLp_of_hasCompactSupport hg.1.2.1
  have ht := sub_nonneg.mpr hx.2.le
  have hv := Adjoint.memLp_freeAdjoint (p := 2) hg.1.1.continuous hg.1.2.1 h b ht
    (by norm_num) (by finiteness)
  rw [← Real.norm_eq_abs]
  refine (norm_dot_le ((hd.const_smul _).sub hl) hv).trans
    (mul_le_mul ?_ ?_ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd.eLpNorm_ne_top,hl.eLpNorm_ne_top⟩)
      ((eLpNorm_sub_le (by norm_num)).trans (add_le_add (scale_le (hh.2 x) _ _) le_rfl))
  · exact ENNReal.toReal_mono hm.eLpNorm_ne_top
      (Adjoint.freeAdjoint_le hg.1.1.continuous h b ht (by norm_num) (by finiteness))

private def response (K : Set Plane) (T : Evolution) (E : Field) (q : Trajectory)
    (b s : ℝ) : Field :=
  (exterior K q.a).indicator (T.projected q.a q.h b s (q.lam • E))

private def error (K : Set Plane) (T : Evolution) (E : Field) (q : Trajectory)
    (b s : ℝ) : Field := response K T E q b s - q.lam • E

private theorem test_bound (A : VolterraJoint.Operators K T P) (hE : Lift E)
    {q : Trajectory} (hq : q.Solution K T E) (hg : test g)
    (hex : tsupport g ⊆ exterior K q.a) (hs : b-s ∈ Ioc 0 1)
    (hm : mismatch K T q b g 1 < ⊤) :
    |dot (error K T E q b s) g| ≤
      (eLpNorm E 4 volume).toReal * (mismatch K T q b g 1).toReal +
      (eLpNorm (Dx 0 E) 2 volume + eLpNorm (lap E) 2 volume).toReal *
        (eLpNorm g 2 volume).toReal * (b-s) := by
  have hsb := sub_pos.mp hs.1
  have htest : SmoothTest (exterior K q.a) g := ⟨hg.1.1,hg.1.2.1,hex⟩
  have h₂ := lift_memLp (p := 2) hE
  have h₄ := lift_memLp (p := 4) hE
  have hq₂ := h₂.const_smul q.lam
  have hg₂ : MemLp g 2 volume := hg.1.1.continuous.memLp_of_hasCompactSupport hg.1.2.1
  have hd := duality_of_window A.window A.helmholtz A.dual A.project
  obtain ⟨hp,he⟩ := projected_test A.body hd hq htest hg.2 hsb hq₂
  have hΩ := measurable_exterior A.body q.a
  have hv := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hp
  have hdiff := dot_diff A.body A.window hq htest hg.2 hsb h₂
  have hm' : eLpNorm (Weak.diff K T q b g (b-s)) (4/3) volume ≤ mismatch K T q b g 1 :=
    le_biSup (fun τ => eLpNorm (Weak.diff K T q b g τ) (4/3) volume)
      (show b-s ∈ Icc 0 1 from ⟨hs.1.le,hs.2⟩)
  have hsmall := DotHolder.dot_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal h₄.eLpNorm_ne_top).symm.le
    (hm'.trans_eq (ENNReal.ofReal_toReal hm.ne).symm)
  have hf := free_estimate hE hg (FreeLift.continuous_speed hq.2.2.1)
    (speed hq.2.2.1) hsb
  rw [error, response, dot_sub_left (integrable_inner hv hg₂) (integrable_inner hq₂ hg₂),
    dot_indicator_left hΩ, he, dot_smul_left, dot_smul_left, ← mul_sub, abs_mul,
    abs_of_nonneg hq.2.1.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hq.2.1.2).trans ?_
  rw [hdiff] at hsmall
  exact (abs_sub_le _ _ _).trans (add_le_add hsmall hf)

variable {Q : ℕ → Trajectory} {t r : ℕ → ℝ}

private theorem tests (A : VolterraJoint.Operators K T P) (hE : Lift E)
    (hvan : VanishingBody K T) (hd : Compact.SequenceData K T E Q t)
    (hr : ∀ n, r n < t n) (hl : Tendsto (fun n => t n - r n) atTop (𝓝 0)) :
    TestLimit (fun n => error K T E (Q n) (t n) (r n)) := by
  intro g hg
  have hm : Tendsto (fun n => mismatch K T (Q n) (t n) g 1) atTop (𝓝 0) :=
    hvan (fun n => (Q n).a) (fun n => (Q n).h) t g 1
      ⟨hd.shrink,fun n => ⟨(Q n).h.mono',drive_bounds (hd.solution n).2.2.1⟩,
        hg.1,hg.2,one_pos⟩
  have hex := (tendsto_nhds_of_tendsto_nhdsWithin hd.shrink).eventually
    (Adjoint.eventually_exterior A.body hg.1)
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hm).const_mul
    (eLpNorm E 4 volume).toReal).add (hl.const_mul
      ((eLpNorm (Dx 0 E) 2 volume + eLpNorm (lap E) 2 volume).toReal *
        (eLpNorm g 2 volume).toReal))
  rw [ENNReal.toReal_zero, mul_zero, mul_zero, add_zero] at hlim
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [hex, hl.eventually (gt_mem_nhds zero_lt_one),
    hm.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn hx hy
  rw [Real.norm_eq_abs]
  exact test_bound A hE (hd.solution n) hg hn ⟨sub_pos.mpr (hr n), le_of_lt hx⟩ hy

private theorem uniform_four (A : VolterraJoint.Operators K T P) (hE : Lift E)
    (hd : Compact.SequenceData K T E Q t) (hr : ∀ n, r n < t n)
    (hl : Tendsto (fun n => t n - r n) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      eLpNorm (error K T E (Q n) (t n) (r n)) 4 volume ≤ ENNReal.ofReal M := by
  obtain ⟨B⟩ := Smoothing.bounds A.window A.helmholtz (Smoothing.projected_of_laws A.project)
    one_pos (le_refl 4)
  let C := B.D * eLpNorm E 4 volume + eLpNorm E 4 volume
  have hf := (lift_memLp (p := 4) hE).eLpNorm_lt_top
  have hC : C < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top B.dfin hf,hf⟩
  refine ⟨C.toReal + 1, by positivity, ?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hq := hd.solution n
  have hb := B.projected hq (r n) (t n) ⟨sub_pos.mpr (hr n),le_of_lt hn⟩ _
    ((lift_memLp hE).const_smul (Q n).lam) ((lift_memLp hE).const_smul (Q n).lam)
  rw [ENNReal.ofReal_ofNat] at hb
  have he := scale_le hq.2.1 E 4
  refine le_trans (b := C) ?_ ((ENNReal.ofReal_toReal hC.ne).symm.le.trans
    (ENNReal.ofReal_le_ofReal (lt_add_one _).le))
  rw [error, response]
  refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ?_ he)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict
    (measurable_exterior A.body (Q n).a).nullMeasurableSet]
  exact hb.trans (mul_le_mul_right he _)

private theorem lift_limit {u : ℕ → Field} (hE : Lift E) (htest : TestLimit u)
    (hfour : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, eLpNorm (u n) 4 volume ≤ ENNReal.ofReal M) :
    Tendsto (fun n => dot (u n) E) atTop (𝓝 0) := by
  obtain ⟨M,hM,hb⟩ := hfour
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 2 / M := by positivity
  obtain ⟨g,hg,he⟩ := Cutoff.pointRemoval E ⟨hE.1,hE.2.1,subset_univ _⟩
    hE.2.2.2.1 _ hδ
  have hgm : MemLp g (4/3) volume := hg.1.1.continuous.memLp_of_hasCompactSupport hg.1.2.1
  filter_upwards [hb, Metric.tendsto_nhds.mp (htest g hg) _ (half_pos hε)] with n hn hn'
  have hu := (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 4)).mpr
    (hn.trans_lt ENNReal.ofReal_lt_top)
  have := conjugate
  have hcut := DotHolder.dot_le hM.le hδ.le hn he
  rw [dot_sub_right (integrable_inner hu (lift_memLp (p := 4/3) hE)) (integrable_inner hu hgm),
    mul_div_cancel₀ _ hM.ne'] at hcut
  rw [Real.dist_eq] at hn' ⊢
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt hcut hn').trans_eq (add_halves ε))

/-- As the body shrinks and the positive lag tends to zero, the projected
lift extended by zero recovers the full lift in L², with the same amplitude.
There is no restriction on the sign of the starting times. -/
theorem short {K : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
    (A : VolterraJoint.Operators K T P) (hE : Lift E) (hvan : VanishingBody K T)
    (hp : LiftMild.ProjectedRegular K T) (ht : EnergyTest.Testing K)
    (hlaws : MildWeak.SpatialLaws K T) {Q : ℕ → Trajectory} {t r : ℕ → ℝ}
    (hd : Compact.SequenceData K T E Q t) (hr : ∀ n, r n < t n)
    (hl : Tendsto (fun n => t n - r n) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((exterior K (Q n).a).indicator
      (T.projected (Q n).a (Q n).h (t n) (r n) ((Q n).lam • E)) -
      (Q n).lam • E) 2 volume) atTop (𝓝 0) := by
  have hw := lift_limit hE (tests A hE hvan hd hr hl) (uniform_four A hE hd hr hl)
  have hz := ENNReal.tendsto_ofReal (hw.abs.const_mul 2).sqrt
  rw [abs_zero, mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero] at hz
  refine tendsto_const_nhds.squeeze hz (fun _ => bot_le) fun n => ?_
  have hq := hd.solution n
  have h₂ := lift_memLp (p := 2) hE
  have he := h₂.const_smul (Q n).lam
  have hL := hlaws.laws A.window A.helmholtz (Smoothing.projected_of_laws A.project) A.compose
  have hb : eLpNorm (response K T E (Q n) (t n) (r n)) 2 volume ≤
      eLpNorm ((Q n).lam • E) 2 volume := by
    rw [response, eLpNorm_indicator_eq_eLpNorm_restrict
      (measurable_exterior A.body (Q n).a).nullMeasurableSet]
    exact (contraction hp ht hL hq.1 (FreeLift.continuous_speed hq.2.2.1)
      (speed hq.2.2.1) (hr n) (he.restrict _)).trans
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hf := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hb.trans_lt he.eLpNorm_lt_top)
  exact (ENNReal.le_ofReal_iff_toReal_le (hf.sub he).eLpNorm_ne_top (Real.sqrt_nonneg _)).mpr
    (Real.le_sqrt_of_sq_le (gap hq.2.1 h₂ hb))

end Finn.ProbeImpulse
