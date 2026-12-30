-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.StreamBuild

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.StreamBuild

open Vorticity

/-! Primitives for locally integrable data. On a bounded rectangle we
insert an extra integration coordinate and use the two oriented triangles
in the interval integral. This treats the given representative directly. -/

variable {u : Field} {ρ v : ℝ → ℝ} {f g : Scalar}

theorem component_local (hu : LocallyIntegrable u volume) (i : Fin 2) :
    LocallyIntegrable (fun p => u p i) volume := by
  intro p
  obtain ⟨S,hS,hi⟩ := hu p
  exact ⟨S,hS,hi.eval_piLp i⟩

theorem snd_local (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun p : Plane => v p.2) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hx := hK.image (continuous_fst : Continuous (Prod.fst : Plane → ℝ))
  have hy := hK.image (continuous_snd : Continuous (Prod.snd : Plane → ℝ))
  have : IsFiniteMeasure (volume.restrict (Prod.fst '' K)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hx.measure_lt_top⟩
  have hi := (hv.integrableOn_isCompact hy).comp_snd (volume.restrict (Prod.fst '' K))
  unfold IntegrableOn at *
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hi
  exact hi.mono_measure (Measure.restrict_mono_set _ fun p hp =>
    ⟨⟨p,hp,rfl⟩,⟨p,hp,rfl⟩⟩)

theorem average_local (hρ : Weight ρ) (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (average ρ f) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let S := tsupport ρ
  have hS : IsCompact S := hρ.compact
  have hi : IntegrableOn (fun p : Plane => f p * ρ p.1) (S ×ˢ K) :=
    (hf.integrableOn_isCompact (hS.prod hK)).mul_continuousOn
      (hρ.smooth.continuous.comp continuous_fst).continuousOn (hS.prod hK)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  refine hi.integral_prod_right.congr (ae_of_all _ fun y => ?_)
  change (∫ x in S, f (x,y) * ρ x) = ∫ x, ρ x * f (x,y)
  simp_rw [mul_comm (f (_,y))]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

private theorem primitive_box {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {ν : Measure ℝ} [SFinite ν]
    (hf : Integrable f ((volume.restrict (Icc a b)).prod ν)) :
    Integrable (fun p : Plane => ∫ x in (0:ℝ)..p.1, f (x,p.2))
      ((volume.restrict (Icc a b)).prod ν) := by
  let μ := volume.restrict (Icc a b)
  have hi : Integrable (fun z : Plane × ℝ => f (z.2,z.1.2)) ((μ.prod ν).prod μ) :=
    (measurePreserving_prodAssoc μ ν μ).integrable_comp_of_integrable (hf.swap.comp_snd μ)
  have hpos : MeasurableSet {z : Plane × ℝ | z.2 ∈ Ioc 0 z.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hneg : MeasurableSet {z : Plane × ℝ | z.2 ∈ Ioc z.1.1 0} :=
    (measurableSet_lt measurable_fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hm : ∀ᵐ p ∂μ.prod ν, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  refine ((hi.indicator hpos).integral_prod_left.sub (hi.indicator hneg).integral_prod_left).congr ?_
  filter_upwards [hm] with p hp
  change (∫ x, (Ioc 0 p.1).indicator (fun x => f (x,p.2)) x ∂μ) -
    (∫ x, (Ioc p.1 0).indicator (fun x => f (x,p.2)) x ∂μ) = _
  unfold μ
  rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (show Ioc 0 p.1 ⊆ Icc a b from
      fun _ h => ⟨ha.trans h.1.le, h.2.trans hp.2⟩),
    Measure.restrict_restrict_of_subset (show Ioc p.1 0 ⊆ Icc a b from
      fun _ h => ⟨hp.1.trans h.1.le, h.2.trans hb⟩)]
  rfl

theorem primitive_local (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (primitive u) volume := by
  intro p
  let a := min 0 p.1 - 1
  let b := max 0 p.1 + 1
  have ha : a < min 0 p.1 := sub_lt_self _ one_pos
  have hb : max 0 p.1 < b := lt_add_one _
  let J := Icc (p.2-1) (p.2+1)
  have hJ : J ∈ 𝓝 p.2 := Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _)
  refine ⟨Icc a b ×ˢ J, prod_mem_nhds (Icc_mem_nhds
    (ha.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hb)) hJ, ?_⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply primitive_box (ha.le.trans (min_le_left _ _)) ((le_max_left _ _).trans hb.le)
    (f := fun p => u p 1)
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (component_local hu 1).integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)



/-- Almost every horizontal slice is locally integrable simultaneously
on all bounded intervals. -/
theorem horizontal_slices (hf : LocallyIntegrable f volume) :
    ∀ᵐ y : ℝ, LocallyIntegrable (fun x => f (x,y)) volume := by
  let I (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
  have hi (n : ℕ) : ∀ᵐ y : ℝ, y ∈ I n → IntegrableOn (fun x => f (x,y)) (I n) := by
    have hk : IsCompact (I n) := isCompact_Icc
    have hm := hf.integrableOn_isCompact (hk.prod hk)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hm
    exact (ae_restrict_iff' hk.measurableSet).mp hm.prod_left_ae
  filter_upwards [ae_all_iff.mpr hi] with y hy
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt (max |x| |y|)
  have hx := abs_lt.mp ((le_max_left _ _).trans_lt hn)
  have hy' := abs_lt.mp ((le_max_right _ _).trans_lt hn)
  exact ⟨I n, Icc_mem_nhds hx.1 hx.2, hy n ⟨hy'.1.le,hy'.2.le⟩⟩

theorem continuous_antiderivative (hv : LocallyIntegrable v volume) :
    Continuous (fun y => ∫ z in (0:ℝ)..y, v z) :=
  intervalIntegral.continuous_primitive
    (fun _ _ => (intervalIntegrable_iff').mpr (hv.integrableOn_isCompact isCompact_uIcc)) 0

/-- The one-dimensional weak derivative formula for an oriented
antiderivative based at zero. -/
theorem antiderivative_parts (hv : LocallyIntegrable v volume)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    (∫ y, (∫ z in (0:ℝ)..y, v z) * deriv φ y) = ∫ y, -(v y) * φ y := by
  obtain ⟨c,hc⟩ := (show IsCompact (tsupport φ) from hk).bddBelow
  obtain ⟨d,hd⟩ := (show IsCompact (tsupport φ) from hk).bddAbove
  let a := min 0 c - 1
  let b := max 0 d + 1
  have ha : a < min 0 c := sub_lt_self _ one_pos
  have hb : max 0 d < b := lt_add_one _
  have h₀ : (0:ℝ) ∈ Icc a b := ⟨ha.le.trans (min_le_left _ _), (le_max_left _ _).trans hb.le⟩
  have hab := h₀.1.trans h₀.2
  have hs : tsupport φ ⊆ Ioo a b := fun _ hx =>
    ⟨ha.trans_le ((min_le_right _ _).trans (hc hx)),
      ((hd hx).trans (le_max_right _ _)).trans_lt hb⟩
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hv.integrableOn_isCompact isCompact_Icc)
  have haφ : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hs h).1
  have hbφ : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hs h).2
  rw [← uIcc_of_le hab] at h₀
  have hP := hi.absolutelyContinuousOnInterval_intervalIntegral h₀
  have hp := hP.integral_deriv_mul_eq_sub hφ.contDiffOn.absolutelyContinuousOnInterval
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, hbφ, haφ,
    mul_zero, mul_zero, sub_zero] at hp
  have hz : (∫ y, v y * φ y + (∫ z in (0:ℝ)..y, v z) * deriv φ y) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b)
      (fun y hy => by
        have hn : y ∉ tsupport φ := fun h => hy (hs h)
        simp [image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn])]
    refine Eq.trans (integral_congr_ae ?_) hp
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral] with y hy hy'
    have hy'' : y ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hy
    rw [(hy' hy'' 0 h₀).deriv]
  have i₁ : Integrable (fun y => v y * φ y) :=
    hv.integrable_smul_right_of_hasCompactSupport hφ.continuous hk
  have i₂ : Integrable (fun y => (∫ z in (0:ℝ)..y, v z) * deriv φ y) :=
    (continuous_antiderivative hv).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (hφ.continuous_deriv le_rfl) hk.deriv
  rw [integral_add i₁ i₂] at hz
  simp only [neg_mul, integral_neg]
  linarith



private theorem horizontal_test (hg : SmoothTest univ g) (y : ℝ) :
    ContDiff ℝ 1 (fun x => g (x,y)) ∧ HasCompactSupport (fun x => g (x,y)) ∧
    deriv (fun x => g (x,y)) = fun x => Dx 0 g (x,y) := by
  refine ⟨(hg.1.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const), ?_, ?_⟩
  · have hk := (show IsCompact (tsupport g) from hg.2.1).image continuous_fst
    refine hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hk.isClosed)
    exact fun x hx => ⟨(x,y), subset_tsupport g hx, rfl⟩
  · funext x
    exact ((hg.1.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))).deriv

private theorem vertical_test (hg : SmoothTest univ g) (x : ℝ) :
    ContDiff ℝ 1 (fun y => g (x,y)) ∧ HasCompactSupport (fun y => g (x,y)) ∧
    deriv (fun y => g (x,y)) = fun y => Dx 1 g (x,y) := by
  refine ⟨(hg.1.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id), ?_, ?_⟩
  · have hk := (show IsCompact (tsupport g) from hg.2.1).image continuous_snd
    refine hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hk.isClosed)
    exact fun y hy => ⟨(x,y), subset_tsupport g hy, rfl⟩
  · funext y
    exact ((hg.1.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))).deriv

private theorem mul_dx_int (hf : LocallyIntegrable f volume) (hg : SmoothTest univ g)
    (i : Fin 2) : Integrable (fun p => f p * Dx i g p) :=
  hf.integrable_smul_right_of_hasCompactSupport
    ((hg.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hg.2.1.fderiv_apply ℝ (axis i))

/-- Horizontal distributional derivative of the primitive. Neither a
divergence condition nor regularity of any specified slice is needed. -/
theorem primitive_parts (hu : LocallyIntegrable u volume) :
    ∀ g, SmoothTest univ g →
      (∫ p, primitive u p * Dx 0 g p) = ∫ p, -(u p 1) * g p := by
  intro g hg
  have hi := mul_dx_int (primitive_local hu) hg 0
  have hj : Integrable (fun p => -(u p 1) * g p) :=
    (component_local hu 1).neg.integrable_smul_right_of_hasCompactSupport hg.1.continuous hg.2.1
  refine (integral_prod_symm _ hi).trans (Eq.trans (integral_congr_ae ?_)
    (integral_prod_symm _ hj).symm)
  filter_upwards [horizontal_slices (component_local hu 1)] with y hy
  obtain ⟨hd,hk,he⟩ := horizontal_test hg y
  have h := antiderivative_parts hy hd hk
  rw [he] at h
  exact h

/-- A function of the second coordinate alone has zero horizontal
derivative, with no regularity assumption beyond local integrability. -/
theorem snd_parts (hv : LocallyIntegrable v volume) (hg : SmoothTest univ g) :
    (∫ p : Plane, v p.2 * Dx 0 g p) = 0 := by
  have hi := mul_dx_int (snd_local hv) hg 0
  refine (integral_prod_symm _ hi).trans (integral_eq_zero_of_ae ?_)
  filter_upwards with y
  obtain ⟨hd,hk,he⟩ := horizontal_test hg y
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hd.differentiable (by simp) x).hasDerivAt)
    ((hd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hk.deriv)
    (hd.continuous.integrable_of_hasCompactSupport hk)
  rw [he] at hz
  rw [integral_const_mul, hz, mul_zero]
  rfl

/-- The vertical primitive lifted to the plane, tested in the second
coordinate. -/
theorem snd_antiderivative_parts (hv : LocallyIntegrable v volume) (hg : SmoothTest univ g) :
    (∫ p : Plane, (∫ z in (0:ℝ)..p.2, v z) * Dx 1 g p) = ∫ p : Plane, -(v p.2) * g p := by
  have hi := mul_dx_int (snd_local (continuous_antiderivative hv).locallyIntegrable) hg 1
  have hj : Integrable (fun p : Plane => -(v p.2) * g p) :=
    (snd_local hv).neg.integrable_smul_right_of_hasCompactSupport hg.1.continuous hg.2.1
  refine (integral_prod _ hi).trans (Eq.trans (integral_congr_ae ?_) (integral_prod _ hj).symm)
  filter_upwards with x
  obtain ⟨hd,hk,he⟩ := vertical_test hg x
  have h := antiderivative_parts hv hd hk
  rw [he] at h
  exact h

theorem vertical_local (hρ : Weight ρ) (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (vertical ρ u) volume :=
  (continuous_antiderivative (average_local hρ (component_local hu 0))).locallyIntegrable

theorem vertical_parts (hρ : Weight ρ) (hu : LocallyIntegrable u volume) (hg : SmoothTest univ g) :
    (∫ p : Plane, vertical ρ u p.2 * Dx 1 g p) =
      ∫ p : Plane, -(average ρ (fun z => u z 0) p.2) * g p :=
  snd_antiderivative_parts (average_local hρ (component_local hu 0)) hg

theorem stream_local (hρ : Weight ρ) (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (stream ρ u) volume :=
  ((primitive_local hu).sub (snd_local (average_local hρ (primitive_local hu)))).sub
    (snd_local (vertical_local hρ hu))

/-- The full horizontal component of the stream law after both
one-dimensional corrections. -/
theorem stream_horizontal (hρ : Weight ρ) (hu : LocallyIntegrable u volume)
    (hg : SmoothTest univ g) :
    (∫ p, stream ρ u p * Dx 0 g p) = ∫ p, U (u p) 0 * g p := by
  have ha := average_local hρ (primitive_local hu)
  have hv := vertical_local hρ hu
  have i₀ := mul_dx_int (primitive_local hu) hg 0
  have i₁ := mul_dx_int (snd_local ha) hg 0
  have i₂ := mul_dx_int (snd_local hv) hg 0
  have i₃ : Integrable (fun p => primitive u p * Dx 0 g p -
      average ρ (primitive u) p.2 * Dx 0 g p) := i₀.sub i₁
  simp only [stream, sub_mul, U, ite_true]
  rw [integral_sub i₃ i₂, integral_sub i₀ i₁, snd_parts hv hg, snd_parts ha hg,
    sub_zero, sub_zero, primitive_parts hu g hg]
/-- Pointwise domination for either orientation of the interval. -/
theorem primitive_le (u : Field) {a b x : ℝ} (h₀ : (0 : ℝ) ∈ Icc a b)
    (hx : x ∈ Icc a b) (y : ℝ) :
    ‖primitive u (x,y)‖ₑ ≤ ∫⁻ z in Icc a b, ‖u (z,y)‖ₑ := by
  have hb (s t : ℝ) (hs : a ≤ s) (ht : t ≤ b) :
      ‖∫ z in Ioc s t, u (z,y) 1‖ₑ ≤ ∫⁻ z in Icc a b, ‖u (z,y)‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono'
      (Measure.restrict_mono_set _ (show Ioc s t ⊆ Icc a b from fun _ h =>
        ⟨hs.trans h.1.le,h.2.trans ht⟩)) ?_)
    intro z
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (u (z,y)) 1)
  change ‖∫ z in (0:ℝ)..x, u (z,y) 1‖ₑ ≤ _
  rcases le_total 0 x with h|h
  · rw [intervalIntegral.integral_of_le h]
    exact hb _ _ h₀.1 hx.2
  · rw [intervalIntegral.integral_symm, eNorm_neg, intervalIntegral.integral_of_le h]
    exact hb _ _ hx.1 h₀.2

/-- The L¹ norm on a rectangle whose horizontal range contains zero
costs at most its width times the L¹ norm of the velocity there. -/
theorem primitive_lintegral_le (hu : LocallyIntegrable u volume)
    {a b : ℝ} (h₀ : (0 : ℝ) ∈ Icc a b) (J : Set ℝ) :
    (∫⁻ p in Icc a b ×ˢ J, ‖primitive u p‖ₑ) ≤
      volume (Icc a b) * ∫⁻ p in Icc a b ×ˢ J, ‖u p‖ₑ := by
  have hm := (primitive_local hu).aestronglyMeasurable.restrict (s := Icc a b ×ˢ J)
  have hm' := hu.aestronglyMeasurable.restrict (s := Icc a b ×ˢ J)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm hm' ⊢
  rw [lintegral_prod_symm _ hm.eNorm, lintegral_prod_symm _ hm'.eNorm,
    ← lintegral_const_mul' _ _ measure_Icc_lt_top.ne]
  apply lintegral_mono
  intro y
  dsimp only
  rw [mul_comm, ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact primitive_le u h₀ hx y

end Finn.StreamBuild
