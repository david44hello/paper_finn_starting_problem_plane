-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StreamBuild
public import Finn.WindowDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StreamAnnular

open Vorticity FarSource

/-! The annular estimate for the weak stream in Lemma 5. On bounded
tests the polar divergence solver also produces a bounded field, so
the distributional integration by parts applies before we know any
higher integrability of the stream. -/

section Solver

open RingDiv

private theorem primitive_le {a b t C : ℝ} {f : ℝ → ℝ}
    (ht : t ≤ b) (hC : 0 ≤ C) (hf : ∀ x ∈ Ioo a b, ‖f x‖ ≤ C) :
    ‖∫ x in Ioo a t, f x‖ ≤ C * volume.real (Ioo a b) := by
  have hs : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top
    (fun x hx => hf x (hs hx))).trans ?_
  exact mul_le_mul_of_nonneg_left (measureReal_mono hs) hC

private theorem norm_frame {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖(!₂[x,y] : Vec)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simpa using h

private theorem vector_le {F : Scalar} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ p ∈ rect, ‖F p‖ ≤ M) {p : Plane} (hp : p ∈ rect) :
    ‖vector F p‖ ≤ M * volume.real radii + (M + M) * volume.real angles := by
  have ha (s : ℝ) (hs : s ∈ radii) : ‖avg F s‖ ≤ M := by
    have hb : ‖∫ θ in angles, F (s,θ)‖ ≤ M * volume.real angles :=
      norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top
        (fun θ hθ => hf (s,θ) ⟨hs,hθ⟩)
    rw [avg, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    have hπ : 0 < 2 * Real.pi := by positivity
    rw [angles, Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal hπ.le, mul_left_comm, inv_mul_cancel₀ hπ.ne', mul_one]
  have hr : ‖radial F p.1‖ ≤ M * volume.real radii :=
    primitive_le hp.1.2.le hM ha
  have ht : ‖angular F p‖ ≤ (M + M) * volume.real angles :=
    primitive_le hp.2.2.le (add_nonneg hM hM) fun θ hθ =>
      (norm_sub_le _ _).trans (add_le_add (hf (p.1,θ) ⟨hp.1,hθ⟩) (ha _ hp.1))
  unfold vector
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_frame (Real.cos_sq_add_sin_sq _), mul_one, norm_div,
      Real.norm_eq_abs p.1, abs_of_nonneg (zero_le_one.trans hp.1.1.le)]
    exact (div_le_self (norm_nonneg _) hp.1.1.le).trans hr
  · rw [norm_smul, norm_frame (x := -Real.sin p.2) (y := Real.cos p.2)
      (by rw [neg_sq, Real.sin_sq_add_cos_sq]), mul_one]
    exact ht

/-- The bounded-load endpoint for the same solver as in the finite exponent estimate. -/
theorem solve_top {f : Scalar} (hi : Integrable f)
    (hb : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) : MemLp (solve f) ⊤ volume := by
  obtain ⟨C,hC⟩ := hb
  have h0 := (norm_nonneg _).trans (hC 0)
  let M := 2 * C
  have hM : 0 ≤ M := by unfold M; positivity
  have hl (p : Plane) (hp : p ∈ rect) : ‖load f p‖ ≤ M := by
    rw [load, norm_mul, Real.norm_of_nonneg (zero_le_one.trans hp.1.1.le)]
    exact mul_le_mul (hp.1.2.le.trans (by norm_num : (3/2:ℝ) ≤ 2))
      (hC _) (norm_nonneg _) (by norm_num)
  have hm := ((estimate one_pos (rectangleEstimate le_rfl (by finiteness))).choose_spec.2 f
    (memLp_one_iff_integrable.mpr hi)).1
  refine memLp_top_of_bound hm.aestronglyMeasurable
    (M * volume.real radii + (M + M) * volume.real angles) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ annulus ∩ polarCoord.source
  · rw [solve, indicator_of_mem hx]
    exact vector_le hM hl (cartesian x hx)
  · rw [solve, indicator_of_notMem hx, norm_zero]
    positivity

end Solver

variable {r p : ℝ} {ψ ρ g : Scalar} {u B : Field} {A M : ℝ≥0∞}

private theorem compact {E : Type} [Zero E] {f : Plane → E} (hs : tsupport f ⊆ annulus) :
    HasCompactSupport f :=
  (Geometry.isCompact_closedDisk (3/2)).of_isClosed_subset
    (isClosed_tsupport f) fun _ hx => (hs hx).2.le

private theorem flux_le (hrp : r.HolderConjugate p)
    (hu : MemLp u (ENNReal.ofReal r) (dx annulus))
    (hs : tsupport B ⊆ annulus) (hb : MemLp B (ENNReal.ofReal p) volume) :
    ‖∫ y, ∑ i, U (u y) i * B y i‖ₑ ≤
      eLpNorm u (ENNReal.ofReal r) (dx annulus) * eLpNorm B (ENNReal.ofReal p) volume := by
  let R : Vec → Vec := fun x => WithLp.toLp 2 (U x)
  have hc : Continuous R := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases hi : i = 0
    · simp only [U, ite_eq_left hi]
      exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).neg
    · simp only [U, ite_eq_right hi]
      exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hn (x : Vec) : ‖R x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two, R, U, add_comm]
  have he : eLpNorm (R ∘ u) (ENNReal.ofReal r) (dx annulus) =
      eLpNorm u (ENNReal.ofReal r) (dx annulus) :=
    eLpNorm_congr_norm_ae (hc.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      hu.aestronglyMeasurable (ae_of_all _ fun _ => hn _)
  have hu' : MemLp (R ∘ u) (ENNReal.ofReal r) (dx annulus) :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hrp.pos)).mpr
      (he.trans_lt hu.eLpNorm_lt_top)
  have hpair : (∫ y, ∑ i, U (u y) i * B y i) = pairing annulus (R ∘ u) B := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := annulus)]
    · simp [pairing, dx, R, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport B from fun h => hy (hs h))]
  rw [hpair, ← he]
  exact (Window.pairing_le hrp hu' (hb.restrict annulus).eLpNorm_lt_top).trans
    (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

/-- Dual to subtracting the mass of a test times the fixed unit bump. -/
private def shifted (ψ ρ : Scalar) : Scalar := fun y => ψ y - ∫ z, ψ z * ρ z

private theorem shifted_pair (hψ : LocallyIntegrable ψ volume) (hρ : UnitBump ρ)
    (hs : tsupport g ⊆ annulus) (hg : Integrable g)
    (hi : Integrable (fun y => ψ y * centered g ρ y)) :
    (∫ y, shifted ψ ρ y * g y ∂dx annulus) = ∫ y, ψ y * centered g ρ y := by
  have ha : Integrable (fun y => ψ y * ρ y) :=
    hψ.integrable_smul_right_of_hasCompactSupport hρ.1.1.continuous hρ.1.2.1
  let a := ∫ z, ψ z * ρ z
  let m := ∫ z, g z
  have he : (fun y => shifted ψ ρ y * g y) =
      fun y => ψ y * centered g ρ y + m * (ψ y * ρ y) - a * g y := by
    funext y
    unfold shifted centered m a
    ring
  rw [dx, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [he, integral_sub (hi.fun_add (ha.const_mul m)) (hg.const_mul a),
      integral_add hi (ha.const_mul m), integral_const_mul, integral_const_mul]
    unfold m a
    ring
  · intro y hy
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport g from fun h => hy (hs h))]

private theorem centered_bounded (hρ : UnitBump ρ) (hg : ∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) :
    ∃ C : ℝ, ∀ y, ‖centered g ρ y‖ ≤ C := by
  obtain ⟨K,hK⟩ := hρ.1.2.1.exists_bound_of_continuous hρ.1.1.continuous
  obtain ⟨C,hC⟩ := hg
  refine ⟨C + ‖∫ z, g z‖ * K, fun y => (norm_sub_le _ _).trans (add_le_add (hC y) ?_)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _)

/-- Testing costs one application of the mean subtraction and one
application of the divergence solver, both on the dual space. -/
private theorem test_le (parts : StreamBuild.DivParts) (hrp : r.HolderConjugate p)
    (hρ : UnitBump ρ)
    (hA : ∀ f : Scalar, MemLp f (ENNReal.ofReal p) volume →
      MemLp (RingDiv.solve f) (ENNReal.ofReal p) volume ∧
      eLpNorm (RingDiv.solve f) (ENNReal.ofReal p) volume ≤ A * eLpNorm f (ENNReal.ofReal p) volume)
    (hl : LocallyIntegrable u volume) (hu : MemLp u (ENNReal.ofReal r) (dx annulus))
    (hψ : LocallyIntegrable ψ volume) (hw : StreamBuild.Weak u ψ)
    (hg : Bound (ENNReal.ofReal p) g M) (hb : ∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) :
    ‖∫ y, shifted ψ ρ y * g y ∂dx annulus‖ₑ ≤
      (A * (1 + bumpCost ρ (ENNReal.ofReal p)) * eLpNorm u (ENNReal.ofReal r) (dx annulus)) * M := by
  have hp : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hrp.symm.lt.le
  have hc := hg.center hρ hp
  have hz := centered_zero hρ (hg.integrable hp)
  have hs := RingDiv.support hc.support hz
  have hbc := centered_bounded hρ hb
  obtain ⟨hi,he⟩ := parts u hl ψ hψ hw _ hz.1 hbc _ (compact hs) (solve_top hz.1 hbc)
    (RingDiv.equation hc.support hz) (compact hc.support)
  obtain ⟨hm,hn⟩ := hA _ hc.mem
  rw [shifted_pair hψ hρ hg.support (hg.integrable hp) hi, he]
  refine (flux_le hrp hu hs hm).trans ?_
  exact (mul_le_mul_right (hn.trans (mul_le_mul_right hc.le _)) _).trans_eq (by ac_rfl)

/-! Remove both truncations only in integrable pairings. The Lᵖ norm
of the original stream is recovered after this limit. -/

private theorem extend_test {q C : ℝ≥0∞} {v f : Scalar} (hq : 0 < q)
    (hv : AEStronglyMeasurable v (dx annulus))
    (htest : ∀ g : Scalar, Bound q g (eLpNorm f q (dx annulus)) →
      (∃ K : ℝ, ∀ y, ‖g y‖ ≤ K) →
      ‖∫ y, v y * g y ∂dx annulus‖ₑ ≤ C * eLpNorm f q (dx annulus))
    (hf : MemLp f q (dx annulus)) (hi : Integrable (fun y => v y * f y) (dx annulus)) :
    ‖∫ y, v y * f y ∂dx annulus‖ₑ ≤ C * eLpNorm f q (dx annulus) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let K (n : ℕ) := radius ⁻¹' Icc (1 + δ n) (3/2 - δ n)
  have hc (n) : IsClosed (K n) := isClosed_Icc.preimage continuous_radius
  have hs (n) : K n ⊆ annulus := by
    intro y hy
    have hd : 0 < δ n := by unfold δ; positivity
    exact ⟨(lt_add_of_pos_right _ hd).trans_le hy.1,
      hy.2.trans_lt (sub_lt_self _ hd)⟩
  let m := hf.aestronglyMeasurable
  let F := m.mk f
  have he : f =ᵐ[dx annulus] F := m.ae_eq_mk
  let S (n : ℕ) := K n ∩ {y | ‖F y‖ ≤ (n : ℝ)}
  have hm (n) : MeasurableSet (S n) :=
    (hc n).measurableSet.inter (measurableSet_le m.stronglyMeasurable_mk.measurable.norm
      measurable_const)
  let g (n : ℕ) := (S n).indicator F
  have hb (n) : Bound q (g n) (eLpNorm f q (dx annulus)) := by
    have hsub : tsupport (g n) ⊆ annulus := by
      refine (closure_minimal ?_ (hc n)).trans (hs n)
      intro y hy
      by_contra hn
      exact hy (indicator_of_notMem (show y ∉ S n from fun h => hn h.1) F)
    have hn : eLpNorm (g n) q volume ≤ eLpNorm f q (dx annulus) := by
      rw [norm_on_annulus hsub, eLpNorm_congr_ae he]
      exact eLpNorm_indicator_le _ (hm n).nullMeasurableSet
    exact ⟨hsub, (memLp_iff_eLpNorm_of_pos hq).mpr (hn.trans_lt hf.eLpNorm_lt_top), hn⟩
  have ht : Tendsto (fun n => ∫ y, v y * g n y ∂dx annulus) atTop
      (𝓝 (∫ y, v y * f y ∂dx annulus)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖v y * f y‖)
      (fun n => hv.mul ((hb n).mem.restrict annulus).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      filter_upwards [he] with y hy
      by_cases h : y ∈ S n <;> simp [g, h, hy]
      positivity
    · filter_upwards [ae_restrict_mem measurable_annulus, he] with y hy hy'
      have h₁ : 0 < radius y - 1 := sub_pos.mpr hy.1
      have h₂ : 0 < 3/2 - radius y := sub_pos.mpr hy.2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδ.eventually (gt_mem_nhds h₁), hδ.eventually (gt_mem_nhds h₂),
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖F y‖)] with n hn hn' hn''
      have hyS : y ∈ S n := ⟨⟨by linarith, by linarith⟩, hn''⟩
      simp [g, hyS, hy']
  apply le_of_tendsto' ht.eNorm
  intro n
  refine htest _ (hb n) ⟨n, fun y => ?_⟩
  by_cases hy : y ∈ S n
  · rw [show g n = (S n).indicator F from rfl, indicator_of_mem hy]
    exact hy.2
  · simp [g, hy]

private theorem norm_le {v : Scalar} {C : ℝ≥0∞} (hrp : r.HolderConjugate p)
    (hv : AEStronglyMeasurable v (dx annulus))
    (htest : ∀ (g : Scalar) {M}, Bound (ENNReal.ofReal p) g M →
      (∃ K : ℝ, ∀ y, ‖g y‖ ≤ K) → ‖∫ y, v y * g y ∂dx annulus‖ₑ ≤ C * M) :
    eLpNorm v (ENNReal.ofReal r) (dx annulus) ≤ C := by
  let _ := finite_annulus
  let e : Vec := EuclideanSpace.single 0 1
  let w : Field := fun y => v y • e
  have hm : AEStronglyMeasurable w (dx annulus) := hv.smul aestronglyMeasurable_const
  have hn : ‖e‖ = 1 := by simp [e]
  rw [eLpNorm_congr_norm_ae hv hm (ae_of_all _ fun y => by simp [w, norm_smul, hn])]
  apply Window.norm_le_of_test hrp hm
  intro f hf hi
  have he : (fun y => inner ℝ (w y) (f y)) = fun y => v y * f y 0 := by
    funext y
    simp [w, real_inner_smul_left, e, EuclideanSpace.inner_single_left]
  rw [he] at hi ⊢
  refine (extend_test (ENNReal.ofReal_pos.mpr hrp.symm.pos) hv
    (fun g => htest g) (hf.eval_piLp 0) hi).trans ?_
  exact mul_le_mul_right (eLpNorm_mono (hf.eval_piLp 0).aestronglyMeasurable
    (fun y => PiLp.norm_apply_le _ _)) _

/-! Return to the prescribed mean on the annulus. -/

private theorem average_le {μ : Measure Plane} [IsFiniteMeasure μ] {v : Scalar}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (ht : q < ⊤) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun _ : Plane => ⨍ y, v y ∂μ) q μ ≤ eLpNorm v q μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have h0 := Measure.measure_univ_ne_zero.mpr hμ
  have hm := measure_ne_top μ univ
  have hr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono ht.ne hq
  have hi : 1 / q.toReal ≤ 1 := div_le_self zero_le_one hr
  have h1 : ‖∫ y, v y ∂μ‖ₑ ≤ eLpNorm v q μ * μ univ ^ (1 - 1/q.toReal) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simpa only [ENNReal.toReal_one, div_one, eLpNorm_one_eq_lintegral_eNorm hv] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hv
  rw [eLpNorm_const _ (zero_lt_one.trans_le hq).ne' hμ, average_eq, eNorm_smul,
    Real.eNorm_of_nonneg (inv_nonneg.mpr measureReal_nonneg), Measure.real,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 hm), ENNReal.ofReal_toReal hm]
  refine (mul_le_mul_left (mul_le_mul_right h1 _) _).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hi)
    (by positivity), sub_add_cancel, ENNReal.rpow_one, mul_left_comm,
    ENNReal.inv_mul_cancel h0 hm, mul_one]

private theorem local_integral (hψ : LocallyIntegrable ψ volume) :
    Integrable ψ (dx annulus) :=
  (hψ.integrableOn_isCompact (Geometry.isCompact_closedDisk (3/2))).mono_set
    (fun _ hy => hy.2.le)

private theorem normalize_le {q : ℝ≥0∞} (hq : 1 ≤ q) (ht : q < ⊤)
    (hψ : LocallyIntegrable ψ volume) (ρ : Scalar) :
    eLpNorm (StreamBuild.normalize ψ) q (dx annulus) ≤
      2 * eLpNorm (shifted ψ ρ) q (dx annulus) := by
  let _ := finite_annulus
  by_cases hμ : dx annulus = 0
  · simp [hμ]
  let _ : NeZero (dx annulus) := ⟨hμ⟩
  let c := ∫ z, ψ z * ρ z
  have hi := local_integral hψ
  have hv : Integrable (shifted ψ ρ) (dx annulus) := hi.sub (integrable_const c)
  have he : StreamBuild.normalize ψ =
      shifted ψ ρ - fun _ => ⨍ y, shifted ψ ρ y ∂dx annulus := by
    funext y
    simp only [StreamBuild.normalize, Pi.sub_apply, shifted]
    rw [average_fun_sub hi (integrable_const c), average_const]
    unfold c
    ring
  rw [he, two_mul]
  exact (eLpNorm_sub_le hq).trans (add_le_add le_rfl (average_le hq ht hv.aestronglyMeasurable))

/-- From distributional integration by parts for bounded compactly supported
divergence primitives, recover the mean-zero stream estimate for every
finite exponent strictly above one. -/
theorem annularBound (parts : StreamBuild.DivParts) : StreamBuild.AnnularBound := by
  intro q hq ht
  obtain ⟨ρ,hρ⟩ := exists_unitBump
  have hq' : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).mpr hq
  let p := Real.conjExponent q.toReal
  have hrp : q.toReal.HolderConjugate p := Real.HolderConjugate.conjExponent hq'
  have hp : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hrp.symm.lt.le
  have hp' : ENNReal.ofReal p < ⊤ := ENNReal.ofReal_lt_top
  obtain ⟨A,hA,hsolve⟩ := RingDiv.estimate (zero_lt_one.trans_le hp)
    (RingDiv.rectangleEstimate hp hp')
  let D := A * (1 + bumpCost ρ (ENNReal.ofReal p))
  have hD : D < ⊤ := ENNReal.mul_lt_top hA
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, bumpCost_lt hρ hp hp'⟩)
  refine ⟨2 * D, ENNReal.mul_lt_top (by finiteness) hD, ?_⟩
  intro u hl hu ψ hψ hw
  have hm : AEStronglyMeasurable (shifted ψ ρ) (dx annulus) :=
    (local_integral hψ).aestronglyMeasurable.sub aestronglyMeasurable_const
  refine (normalize_le hq.le ht hψ ρ).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  have he := ENNReal.ofReal_toReal ht.ne
  have hu' : MemLp u (ENNReal.ofReal q.toReal) (dx annulus) := by rwa [he]
  have H := norm_le (C := D * eLpNorm u (ENNReal.ofReal q.toReal) (dx annulus))
    hrp hm (fun _ _ hg hb => test_le parts hrp hρ hsolve hl hu' hψ hw hg hb)
  rwa [he] at H

end Finn.StreamAnnular
