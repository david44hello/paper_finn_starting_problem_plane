-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.Detection
public import Finn.PlaneUnique
public import Finn.PlaneBase
public import Finn.EnergyUniqueLady
public import Finn.FarSourceFlux
public import Finn.CapacityEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ProbeDetection

open Finn.Weak Finn.Compact

/-! Lemma 6. A bounded sequence in L⁴ has a point in all its closed
convex tail hulls. This suffices to detect weak convergence by testing
divergence and curl, without a Helmholtz projection in L^(4/3). -/

private abbrev Four := Lp Vec 4 (volume : Measure Plane)

local instance four_one : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance dual_one : Fact (1 ≤ (4/3 : ℝ≥0∞)) := by
  constructor
  rw [← ENNReal.toReal_le_toReal (by norm_num) (by finiteness)]
  norm_num

private theorem fourth_point (a b : Vec) :
    ‖a+b‖ₑ ^ 4 + ‖a-b‖ₑ ^ 4 ≤ 8 * (‖a‖ₑ ^ 4 + ‖b‖ₑ ^ 4) := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_pow,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, toReal_eNorm]
  calc
    _ ≤ (‖a+b‖^2 + ‖a-b‖^2)^2 := by
      nlinarith [mul_nonneg (sq_nonneg ‖a+b‖) (sq_nonneg ‖a-b‖)]
    _ = (2 * (‖a‖^2 + ‖b‖^2))^2 := by rw [parallelogram_law_with_norm ℝ]
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖^2 - ‖b‖^2)]

/-- Clarkson's inequality at exponent four, obtained by integrating the
pointwise parallelogram estimate for the Euclidean values. -/
private theorem fourth (x y : Four) :
    ‖x+y‖^4 + ‖x-y‖^4 ≤ 8 * (‖x‖^4 + ‖y‖^4) := by
  have h : ‖x+y‖ₑ ^ 4 + ‖x-y‖ₑ ^ 4 ≤ 8 * (‖x‖ₑ ^ 4 + ‖y‖ₑ ^ 4) := by
    simp only [Lp.eNorm_def, EnergyUnique.norm_four_pow (Lp.aestronglyMeasurable _)]
    rw [← lintegral_add_left' ((Lp.aestronglyMeasurable (x+y)).eNorm.pow_const (4:ℕ)),
      ← lintegral_add_left' ((Lp.aestronglyMeasurable x).eNorm.pow_const (4:ℕ)),
      ← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono_ae
    filter_upwards [Lp.coeFn_add x y, Lp.coeFn_sub x y] with z hz hw
    rw [hz, hw]
    exact fourth_point (x z) (y z)
  have ht := ENNReal.toReal_mono (by finiteness) h
  simpa (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_pow,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, toReal_eNorm] using ht

/-- Choose near-minimizers of the fourth power of the norm in the nested
hulls. The norm of their midpoint has the same lower bound on each tail,
so the fourth-power estimate makes the chosen sequence Cauchy. -/
private theorem nested (S : ℕ → Set Four) (hs : Antitone S)
    (hc : ∀ n, Convex ℝ (S n)) {M : ℝ}
    (hb : ∀ n, ∃ x ∈ S n, ‖x‖ ≤ M) :
    ∃ x : Four, ∀ n, x ∈ closure (S n) := by
  let F := fun x : Four => ‖x‖^4
  let r := fun n => sInf (F '' S n)
  have hl (n : ℕ) {x : Four} (hx : x ∈ S n) : r n ≤ ‖x‖^4 := by
    refine csInf_le ?_ (mem_image_of_mem F hx)
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact pow_nonneg (norm_nonneg _) _
  have hu : BddAbove (range r) := by
    refine ⟨M^4, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx, hm⟩ := hb n
    exact (hl n hx).trans (pow_le_pow_left₀ (norm_nonneg _) hm 4)
  let R := sSup (range r)
  have hchoose (n : ℕ) : ∃ x ∈ S n, ‖x‖^4 < R + 1 / (n + 1 : ℝ) := by
    obtain ⟨y, hy, _⟩ := hb n
    have hr : r n < R + 1 / (n + 1 : ℝ) :=
      (le_csSup hu (mem_range_self n)).trans_lt (lt_add_of_pos_right _ (by positivity))
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
      exists_lt_of_csInf_lt (show (F '' S n).Nonempty from ⟨_, mem_image_of_mem F hy⟩) hr
    exact ⟨x, hx, h⟩
  choose x hx hnorm using hchoose
  have hC : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    let δ := ε^4 / 32
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (range_nonempty r)
      (show R - δ < sSup (range r) from sub_lt_self _ hδ)
    obtain ⟨j, hj⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ))
    refine ⟨max k j, ?_⟩
    intro m hm n hn
    have hm' := hs ((le_max_left _ _).trans hm) (hx m)
    have hn' := hs ((le_max_left _ _).trans hn) (hx n)
    have hmid := hl k (hc k hm' hn' (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      mul_pow] at hmid
    have hsmall (i : ℕ) (hi : max k j ≤ i) : ‖x i‖^4 < R + δ :=
      (hnorm i).trans (add_lt_add_right (hj i ((le_max_right _ _).trans hi)) _)
    rw [dist_eq_norm]
    by_contra! he
    have he' := pow_le_pow_left₀ hε.le he 4
    have h₁ := hsmall m hm
    have h₂ := hsmall n hn
    unfold δ at hk h₁ h₂
    linarith only [hk, h₁, h₂, hmid, he', fourth (x m) (x n)]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨z, fun n => mem_closure_of_tendsto hz ?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  exact hs hi (hx i)

private def Preserves (u : ℕ → Field) (v : Field) : Prop :=
  ∀ f : Field, MemLp f (4/3) volume → ∀ s : Set ℝ, IsClosed s → Convex ℝ s →
    (∀ᶠ n in atTop, dot (u n) f ∈ s) → dot v f ∈ s

/-- The same L⁴ field inherits all eventual closed interval bounds for all
probes. No subsequence extraction depending on the individual tests is needed. -/
private theorem witness {u : ℕ → Field} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ n, eLpNorm (u n) 4 volume ≤ ENNReal.ofReal M) :
    ∃ v : Field, MemLp v 4 volume ∧ Preserves u v := by
  have hu (n : ℕ) : MemLp (u n) 4 volume :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr ((hb n).trans_lt ENNReal.ofReal_lt_top)
  let x : ℕ → Four := fun n => (hu n).toLp (u n)
  let S (n : ℕ) := convexHull ℝ (x '' Ici n)
  have hs : Antitone S := fun _ _ h =>
    convexHull_mono (image_mono (Ici_subset_Ici.mpr h))
  have hM' (n : ℕ) : ∃ y ∈ S n, ‖y‖ ≤ M := by
    refine ⟨x n, subset_convexHull ℝ _ (mem_image_of_mem x self_mem_Ici), ?_⟩
    rw [show x n = (hu n).toLp (u n) from rfl, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb n)).trans_eq
      (ENNReal.toReal_ofReal hM)
  obtain ⟨z, hz⟩ := nested S hs (fun _ => convex_convexHull ℝ _) hM'
  refine ⟨z, Lp.memLp z, ?_⟩
  intro f hf s hsc hsv he
  have := Tested.conjugate
  let L : Four →L[ℝ] ℝ := ((innerSL ℝ (E := Vec)).lpPairing volume 4 (4/3)).flip (hf.toLp f)
  have hL (y : Four) : L y = dot y f := by
    simp only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with a ha
    rw [ha]
    rfl
  have hx (n : ℕ) : L (x n) = dot (u n) f := by
    rw [hL]
    apply integral_congr_ae
    filter_upwards [(hu n).coeFn_toLp] with a ha
    rw [show x n a = u n a from ha]
  obtain ⟨k, hk⟩ := eventually_atTop.mp he
  have hsub : S k ⊆ L ⁻¹' s := by
    refine convexHull_min ?_ (hsv.linear_preimage L.toLinearMap)
    rintro _ ⟨n, hn, rfl⟩
    exact show L (x n) ∈ s from (hx n).symm ▸ hk n hn
  rw [← hL]
  exact closure_minimal hsub (hsc.preimage L.continuous) (hz k)

private theorem Preserves.limit {u : ℕ → Field} {v f : Field}
    (hv : Preserves u v) (hf : MemLp f (4/3) volume)
    (ht : Tendsto (fun n => dot (u n) f) atTop (𝓝 0)) :
    dot v f = 0 := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  exact hv f hf (Metric.closedBall 0 ε) Metric.isClosed_closedBall
    (convex_closedBall _ _) (ht.eventually (Metric.closedBall_mem_nhds _ hε))

private theorem test_mem {Ω : Set Plane} {f : Field} (hf : SmoothTest Ω f) :
    MemLp f (4/3) volume := hf.1.continuous.memLp_of_hasCompactSupport hf.2.1

/-- Remove the puncture only for a single L⁴ witness. -/
private theorem unpunctured (hr : PointRemoval) {v : Field} (hv : MemLp v 4 volume)
    (hz : ∀ φ, test φ → dot v φ = 0)
    {g : Field} (hg : SmoothTest univ g) (hd : ∀ y, divV g y = 0) :
    dot v g = 0 := by
  let B := (eLpNorm v 4 volume).toReal + 1
  have hB : 0 < B := by unfold B; positivity
  have hb : eLpNorm v 4 volume ≤ ENNReal.ofReal B := by
    exact (ENNReal.le_ofReal_iff_toReal_le hv.eLpNorm_ne_top hB.le).mpr
      (le_add_of_nonneg_right zero_le_one)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨φ, hφ, herr⟩ := hr g hg hd (ε/B) (div_pos hε hB)
  rw [Real.dist_eq, ← hz φ hφ, ← Tested.dot_sub_right
    (integrable_pairing hv (test_mem hg)) (integrable_pairing hv (test_mem hφ.1))]
  exact (DotHolder.dot_le hB.le (div_pos hε hB).le hb herr).trans_eq
    (mul_div_cancel₀ _ hB.ne')

/-- The gradients encode zero divergence, and the rotated gradients
encode zero curl. Whole-plane uniqueness then identifies the witness. -/
private theorem witness_zero (hr : PointRemoval) {u : ℕ → Field} {v : Field}
    (hs : ∀ n, Solenoidal univ (u n)) (ht : TestLimit u)
    (hv : MemLp v 4 volume) (hw : Preserves u v) : v =ᵐ[volume] 0 := by
  refine PlaneUnique.ae_zero (by norm_num) (by norm_num) hv ?_ ?_
  · intro g hg
    have hz (n : ℕ) : dot (u n) (PlaneBase.gradient g) = 0 := by
      simpa only [dot, PlaneBase.dot_gradient, dx, Measure.restrict_univ] using hs n g hg
    have h := hw.limit (test_mem (PlaneBase.test_gradient hg))
      (by simp_rw [hz]; exact tendsto_const_nhds)
    simpa only [dot, PlaneBase.dot_gradient, dx, Measure.restrict_univ] using h
  · intro g hg
    simp only [Vorticity.curlTerm_eq]
    exact unpunctured hr hv (fun φ hφ => hw.limit (test_mem hφ.1) (ht φ hφ))
      (Geometry.smoothTest_streamVelocity hg) (Geometry.divV_streamVelocity hg.1)

/-- For uniformly bounded solenoidal fields the punctured tests detect
convergence against every L^(4/3) field, including those of noncompact support. -/
theorem probe_limit (hr : PointRemoval) {u : ℕ → Field} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ n, eLpNorm (u n) 4 volume ≤ ENNReal.ofReal M)
    (hs : ∀ n, Solenoidal univ (u n)) (ht : TestLimit u)
    {f : Field} (hf : MemLp f (4/3) volume) :
    Tendsto (fun n => dot (u n) f) atTop (𝓝 0) := by
  have hzero (s : Set ℝ) (hc : IsClosed s) (hcv : Convex ℝ s)
      (h : ∃ᶠ n in atTop, dot (u n) f ∈ s) : (0 : ℝ) ∈ s := by
    obtain ⟨σ, hσ, hmem⟩ := extraction_of_frequently_atTop h
    obtain ⟨v, hv, hw⟩ := witness (u := u ∘ σ) hM (fun n => hb (σ n))
    have hz := witness_zero hr (fun n => hs (σ n))
      (fun φ hφ => (ht φ hφ).comp hσ.tendsto_atTop) hv hw
    have he : dot v f = 0 := by
      unfold dot
      rw [← integral_zero Plane ℝ (μ := volume)]
      apply integral_congr_ae
      filter_upwards [hz] with a ha
      simp [ha]
    rw [← he]
    exact hw f hf s hc hcv (Eventually.of_forall hmem)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb'
    by_contra h
    apply hb'.not_ge
    apply hzero (Iic b) isClosed_Iic (convex_Iic _)
    simpa only [mem_Iic, not_lt] using not_eventually.mp h
  · intro b hb'
    by_contra h
    apply hb'.not_ge
    apply hzero (Ici b) isClosed_Ici (convex_Ici _)
    simpa only [mem_Ici, not_lt] using not_eventually.mp h

variable {K : Set Plane} {T : Evolution} {E : Field}

private theorem filled_solenoidal {P : Trajectory} {t : ℝ}
    (hK : Body K) (hE : Lift E) (hs : P.Solution K T E) (ht : t ∈ P.I) :
    Solenoidal univ (filled K E P t) := by
  have hm := Tested.measurable_exterior hK P.a
  have hz : MemLp ((exterior K P.a).indicator (P.z E t)) 4 volume :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr (Tested.z_memLp hE hs ht)
  have he := (Geometry.datum_of_smoothTest (Ω := univ) (u := E)
    ⟨hE.1, hE.2.1, subset_univ _⟩ hE.2.2.2.1).2
  let c := P.lam * P.h t
  refine Difference.solenoidal_sub (by simpa [dx] using hz)
    (by simpa [dx] using (Tested.lift_memLp (p := 4) hE).const_smul c)
    (FarSource.solenoidal_extend hm (hs.2.2.2.2.2.1 t ht)) ?_
  intro φ hφ
  change (∫ y, ∑ i, (c • E) y i * Dx i φ y ∂dx univ) = 0
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, integral_const_mul, he φ hφ, mul_zero]

/-- The two extensions differ by a bounded multiple of the lift on a set
of vanishing area. Use absolute continuity of the integral of the pairing. -/
private theorem extension_error {P : ℕ → Trajectory} {t : ℕ → ℝ}
    (hK : Body K) (hE : Lift E) (hd : SequenceData K T E P t)
    {f : Field} (hf : MemLp f (4/3) volume) :
    Tendsto (fun n => dot (slice K P t n - filled K E (P n) (t n)) f) atTop (𝓝 0) := by
  let A := fun n => (exterior K (P n).a)ᶜ
  have ha : Tendsto (volume ∘ A) atTop (𝓝 0) := by
    have hshrink := tendsto_nhds_of_tendsto_nhdsWithin hd.shrink
    have hvol : Tendsto (fun n => ENNReal.ofReal (2 * (P n).a) ^ 2) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal ((hshrink.const_mul 2).pow 2)
      simpa [ENNReal.ofReal_pow (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (hd.solution _).1.1.le)] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol
      (fun _ => zero_le) (fun n => (measure_mono (Capacity.body_subset_disk hK
        (hd.solution n).1.1)).trans (volume_disk_le _))
  have hi := (integrable_pairing (Tested.lift_memLp hE) hf).tendsto_setIntegral_nhds_zero ha
  rw [tendsto_zero_iff_norm_tendsto_zero] at hi ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hi
  let c := (P n).lam * (P n).h (t n)
  have hc : ‖c‖ ≤ 1 := by
    have hlam := (hd.solution n).2.1
    have hh := drive_bounds (hd.solution n).2.2.1 (t n)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam.1 hh.1)]
    exact (mul_le_of_le_one_right hlam.1 hh.2).trans hlam.2
  have heq : slice K P t n - filled K E (P n) (t n) = (A n).indicator (c • E) := by
    funext y
    by_cases hy : y ∈ exterior K (P n).a <;> simp [slice, filled, Trajectory.z, hy, A, c]
  rw [heq, Tested.dot_indicator_left (Tested.measurable_exterior hK _).compl, pairing, dx]
  simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

/-- Detection in Lemma 6 from the history bound and point removal. -/
theorem detection (hK : Body K) (hE : Lift E) (hh : Weak.History K T E)
    (hr : Weak.PointRemoval) : Weak.Detection K T E := by
  intro P t hd htest
  have hmem := hd.slice_memLp hK.2.2.1
  let u := fun n => filled K E (P n) (t n)
  obtain ⟨M, hM, hb⟩ := hh P t hd
  have hbound (n : ℕ) : eLpNorm (u n) 4 volume ≤ ENNReal.ofReal M :=
    (hb n _ (hd.times n)).2
  have hu (n : ℕ) : MemLp (u n) 4 volume :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr ((hbound n).trans_lt ENNReal.ofReal_lt_top)
  have hs (n : ℕ) : Solenoidal univ (u n) :=
    filled_solenoidal hK hE (hd.solution n) (hd.times n)
  have he (f : Field) (hf : MemLp f (4/3) volume) :
      Tendsto (fun n => dot (slice K P t n) f - dot (u n) f) atTop (𝓝 0) := by
    refine (extension_error hK hE hd hf).congr fun n => ?_
    exact Tested.dot_sub_left (integrable_pairing (hmem n) hf) (integrable_pairing (hu n) hf)
  have ht : TestLimit u := by
    intro g hg
    simpa only [sub_zero, sub_sub_cancel] using (htest g hg).sub (he g (test_mem hg.1))
  refine ⟨hmem, fun f _ hf => ?_⟩
  simpa only [sub_add_cancel, add_zero, dot] using
    (he f hf).add (probe_limit hr hM hbound hs ht hf)

end Finn.ProbeDetection
