-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildAverage
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

/-! A closed-graph argument for zero boundary values under superposition.
We work with the velocity and the two columns of its weak gradient in
three copies of L². This avoids evaluating an L² equivalence class at
a spatial point or choosing a measurable family of smooth approximants. -/

variable {Ω : Set Plane} {u v : Field} {G : Force}

private abbrev H (Ω : Set Plane) := Lp Vec 2 (dx Ω)
private abbrev Triple (Ω : Set Plane) := H Ω × H Ω × H Ω

private def cls (Ω : Set Plane) (u : Field) : H Ω := by
  classical
  exact if h : MemLp u 2 (dx Ω) then h.toLp u else 0

private theorem cls_eq (hu : MemLp u 2 (dx Ω)) : cls Ω u = hu.toLp u := by
  simp [cls, hu]

private def col (G : Force) (i : Fin 2) : Field := fun y => G y i

private def jet (Ω : Set Plane) (u : Field) (G : Force) : Triple Ω :=
  (cls Ω u, cls Ω (col G 0), cls Ω (col G 1))

private def jets (Ω : Set Plane) : Set (Triple Ω) :=
  (fun u => jet Ω u (grad u)) '' {u | SmoothTest Ω u}

private theorem test_mem (hu : SmoothTest Ω u) : MemLp u 2 (dx Ω) :=
  (hu.1.continuous.memLp_of_hasCompactSupport (μ := volume) hu.2.1).restrict _

private theorem cls_lin (hu : MemLp u 2 (dx Ω)) (hv : MemLp v 2 (dx Ω)) (a b : ℝ) :
    cls Ω (a • u + b • v) = a • cls Ω u + b • cls Ω v := by
  rw [cls_eq ((hu.const_smul a).add (hv.const_smul b)), cls_eq hu, cls_eq hv]
  rfl

private theorem jets_convex (Ω : Set Plane) : Convex ℝ (jets Ω) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b _ _ _
  change SmoothTest Ω u at hu
  change SmoothTest Ω v at hv
  have hs {w : Field} (hw : SmoothTest Ω w) (c : ℝ) : SmoothTest Ω (c • w) := by
    have ht : tsupport (c • w) ⊆ tsupport w := tsupport_smul_subset_right (fun _ => c) w
    exact ⟨hw.1.const_smul c, hw.2.1.of_isClosed_subset (isClosed_tsupport _) ht,
      ht.trans hw.2.2⟩
  have ha := hs hu a
  have hb := hs hv b
  refine ⟨a • u + b • v, ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
    (tsupport_add _ _).trans (union_subset ha.2.2 hb.2.2)⟩, ?_⟩
  have he (i : Fin 2) : col (grad (a • u + b • v)) i = a • Dx i u + b • Dx i v := by
    funext y
    change fderiv ℝ (a • u + b • v) y (axis i) = _
    rw [fderiv_add (ha.1.differentiable (by simp) y) (hb.1.differentiable (by simp) y),
      fderiv_const_smul (hu.1.differentiable (by simp) y),
      fderiv_const_smul (hv.1.differentiable (by simp) y)]
    rfl
  change jet Ω (a • u + b • v) _ = _
  rw [jet, he, he, cls_lin (test_mem hu) (test_mem hv),
    cls_lin (test_mem (Tested.smooth_Dx hu 0)) (test_mem (Tested.smooth_Dx hv 0)),
    cls_lin (test_mem (Tested.smooth_Dx hu 1)) (test_mem (Tested.smooth_Dx hv 1))]
  rfl

private theorem jets_zero (Ω : Set Plane) : (0 : Triple Ω) ∈ jets Ω := by
  refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_⟩
  have hz : grad 0 = 0 := by ext; simp [grad, Dx]
  change jet Ω 0 (grad 0) = 0
  rw [hz]
  have hc : cls Ω 0 = 0 := cls_eq MemLp.zero
  exact congrArg₂ Prod.mk hc (congrArg₂ Prod.mk hc hc)

private theorem cls_limit {u : ℕ → Field} (hu : ∀ n, MemLp (u n) 2 (dx Ω))
    (hv : MemLp v 2 (dx Ω)) :
    Tendsto (fun n => cls Ω (u n)) atTop (𝓝 (cls Ω v)) ↔
      Tendsto (fun n => eLpNorm (u n - v) 2 (dx Ω)) atTop (𝓝 0) := by
  simp_rw [fun n => cls_eq (hu n), cls_eq hv]
  exact Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _

private theorem jet_mem (h : ZeroTrace Ω u G) : jet Ω u G ∈ closure (jets Ω) := by
  obtain ⟨hu,hG,f,hf,hl,hd⟩ := h
  have hm (i : Fin 2) : MemLp (col G i) 2 (dx Ω) := memLp_pi_iff.mp hG i
  have ht (i : Fin 2) : Tendsto (fun n => cls Ω (Dx i (f n))) atTop (𝓝 (cls Ω (col G i))) := by
    rw [cls_limit (fun n => test_mem (Tested.smooth_Dx (hf n) i)) (hm i)]
    refine tendsto_const_nhds.squeeze hd (fun _ => bot_le) fun n => ?_
    exact eLpNorm_mono ((test_mem (Tested.smooth_Dx (hf n) i)).sub (hm i)).aestronglyMeasurable
      (fun y => norm_le_pi_norm ((grad (f n) - G) y) i)
  have h₁ := (cls_limit (fun n => test_mem (hf n)) hu).mpr hl
  exact mem_closure_of_tendsto (h₁.prodMk_nhds ((ht 0).prodMk_nhds (ht 1)))
    (Eventually.of_forall fun n => ⟨f n,hf n,rfl⟩)

private theorem grad_le (hG : MemLp G 2 (dx Ω)) :
    eLpNorm G 2 (dx Ω) ≤ eLpNorm (col G 0) 2 (dx Ω) + eLpNorm (col G 1) 2 (dx Ω) := by
  have hm (i : Fin 2) : MemLp (col G i) 2 (dx Ω) := memLp_pi_iff.mp hG i
  rw [← eLpNorm_norm _ (hm 0).aestronglyMeasurable, ← eLpNorm_norm _ (hm 1).aestronglyMeasurable]
  refine le_trans ?_ (eLpNorm_add_le (by norm_num))
  apply eLpNorm_mono hG.aestronglyMeasurable
  intro y
  simp only [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

private theorem trace_of_jet (hu : MemLp u 2 (dx Ω)) (hG : MemLp G 2 (dx Ω))
    (h : jet Ω u G ∈ closure (jets Ω)) : ZeroTrace Ω u G := by
  obtain ⟨x,hx,hl⟩ := mem_closure_iff_seq_limit.mp h
  choose f hf he using hx
  have ha := (cls_limit (u := f) (fun n => test_mem (hf n)) hu).mp (by
    simpa only [← he, jet] using hl.fst_nhds)
  have hb (i : Fin 2) : Tendsto (fun n => eLpNorm (Dx i (f n) - col G i) 2 (dx Ω))
      atTop (𝓝 0) := by
    rw [← cls_limit (fun n => test_mem (Tested.smooth_Dx (hf n) i)) (show MemLp (col G i) 2 (dx Ω) from memLp_pi_iff.mp hG i)]
    fin_cases i
    · simpa only [← he, jet] using! hl.snd_nhds.fst_nhds
    · simpa only [← he, jet] using! hl.snd_nhds.snd_nhds
  refine ⟨hu,hG,f,hf,ha,?_⟩
  have hd := (hb 0).add (hb 1)
  rw [zero_add] at hd
  refine tendsto_const_nhds.squeeze hd (fun _ => bot_le) fun n => ?_
  have ht : MemLp (grad (f n)) 2 (dx Ω) :=
    memLp_pi_iff.mpr fun i => test_mem (Tested.smooth_Dx (hf n) i)
  exact grad_le (ht.sub hG)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : Flow} {D : Stress}

private theorem dual_formula (L : H Ω →L[ℝ] ℝ) (hu : MemLp u 2 (dx Ω)) :
    L (cls Ω u) =
      ∫ y, inner ℝ (u y) (((InnerProductSpace.toDual ℝ (H Ω)).symm L) y) ∂dx Ω := by
  rw [cls_eq hu, ← InnerProductSpace.toDual_symm_apply, real_inner_comm, L2.inner_def]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun y hy => by dsimp only; rw [hy])

private theorem dual_avg (hμ : μ univ ≤ 1) (hm : Measurable (Function.uncurry f))
    (hf : mass (μ.prod (dx Ω)) (Function.uncurry f) < ⊤) (L : H Ω →L[ℝ] ℝ) :
    Integrable (fun r => L (cls Ω (f r))) μ ∧
      L (cls Ω (avg μ f)) = ∫ r, L (cls Ω (f r)) ∂μ := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let g := (InnerProductSpace.toDual ℝ (H Ω)).symm L
  have he : (fun r => L (cls Ω (f r))) =ᵐ[μ]
      fun r => ∫ y, inner ℝ (f r y) (g y) ∂dx Ω := by
    filter_upwards [slice_mass hm hf] with r hr
    exact dual_formula L (mem_mass hm.of_uncurry_left hr)
  obtain ⟨hi,hi'⟩ := mean_pair hm hf (Lp.memLp g)
  exact ⟨hi.congr he.symm, (dual_formula L (avg_mem hμ hm hf)).trans
    (hi'.trans (integral_congr_ae he.symm))⟩

def meanGrad (μ : Measure ℝ) (D : Stress) : Force :=
  fun y i => ∫ r, D r y i ∂μ

theorem meanGrad_mem (hμ : μ univ ≤ 1)
    (hm : ∀ i, Measurable (fun p : ℝ × Plane => D p.1 p.2 i))
    (hd : ∀ i, mass (μ.prod (dx Ω)) (fun p => D p.1 p.2 i) < ⊤) :
    MemLp (meanGrad μ D) 2 (dx Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact memLp_pi_iff.mpr fun i => avg_mem (f := fun r y => D r y i) hμ (hm i) (hd i)

/-- Weak gradient and trace are preserved under averaging. The trace
hypothesis is per impulse, with no coherence of its approximants. -/
theorem avg_trace (hμ : μ univ ≤ 1) (hm : Measurable (Function.uncurry f))
    (hf : mass (μ.prod (dx Ω)) (Function.uncurry f) < ⊤)
    (hD : ∀ i, Measurable (fun p : ℝ × Plane => D p.1 p.2 i))
    (hd : ∀ i, mass (μ.prod (dx Ω)) (fun p => D p.1 p.2 i) < ⊤)
    (ht : ∀ᵐ r ∂μ, ZeroTrace Ω (f r) (D r)) :
    ZeroTrace Ω (avg μ f) (meanGrad μ D) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  apply trace_of_jet (avg_mem hμ hm hf) (meanGrad_mem hμ hD hd)
  by_contra hn
  obtain ⟨L,c,hc,hlt⟩ := geometric_hahn_banach_closed_point (jets_convex Ω).closure
    isClosed_closure hn
  have hc₀ := hc 0 (subset_closure (jets_zero Ω))
  rw [map_zero] at hc₀
  let i₀ := ContinuousLinearMap.inl ℝ (H Ω) (H Ω × H Ω)
  let j := ContinuousLinearMap.inr ℝ (H Ω) (H Ω × H Ω)
  let i₁ := j.comp (ContinuousLinearMap.inl ℝ (H Ω) (H Ω))
  let i₂ := j.comp (ContinuousLinearMap.inr ℝ (H Ω) (H Ω))
  have he (u : Field) (G : Force) :
      L (jet Ω u G) = L.comp i₀ (cls Ω u) + (L.comp i₁ (cls Ω (col G 0)) +
        L.comp i₂ (cls Ω (col G 1))) := by
    simp [i₀,i₁,i₂,j,jet,← map_add]
  obtain ⟨h₀,e₀⟩ := dual_avg hμ hm hf (L.comp i₀)
  obtain ⟨h₁,e₁⟩ := dual_avg (f := fun r => col (D r) 0) hμ (hD 0) (hd 0) (L.comp i₁)
  obtain ⟨h₂,e₂⟩ := dual_avg (f := fun r => col (D r) 1) hμ (hD 1) (hd 1) (L.comp i₂)
  have heq : L (jet Ω (avg μ f) (meanGrad μ D)) = ∫ r, L (jet Ω (f r) (D r)) ∂μ := by
    simp_rw [he]
    erw [e₀,e₁,e₂,integral_add h₀ (h₁.add h₂),integral_add h₁ h₂]
  have hi : Integrable (fun r => L (jet Ω (f r) (D r))) μ := by
    simp_rw [he]
    exact h₀.add (h₁.add h₂)
  have hle := integral_mono_ae hi (integrable_const c)
    (ht.mono fun r hr => (hc _ (jet_mem hr)).le)
  rw [integral_const, smul_eq_mul] at hle
  have hμ' : μ.real univ ≤ 1 := by
    simpa only [Measure.real, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hμ
  exact hlt.not_ge (heq.le.trans (hle.trans (mul_le_of_le_one_left hc₀.le hμ')))

theorem avg_sol (hm : Measurable (Function.uncurry f))
    (hf : mass (μ.prod (dx Ω)) (Function.uncurry f) < ⊤)
    (hs : ∀ᵐ r ∂μ, Solenoidal Ω (f r)) : Solenoidal Ω (avg μ f) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  intro ψ hψ
  let g : Field := fun y => WithLp.toLp 2 (fun i => Dx i ψ y)
  have hg : MemLp g 2 (dx Ω) := by
    apply memLp_piLp_iff.mpr
    intro i
    have hd : Continuous (Dx i ψ) :=
      ((hψ.1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := axis i))).continuous
    exact (hd.memLp_of_hasCompactSupport (μ := volume) (hψ.2.1.fderiv_apply ℝ (axis i))).restrict _
  have he (u : Field) (y : Plane) : inner ℝ (u y) (g y) = ∑ i, u y i * Dx i ψ y := by
    simp [g, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hh := (mean_pair hm hf hg).2
  simp_rw [he] at hh
  refine hh.trans ?_
  exact (integral_congr_ae (hs.mono fun r hr => hr ψ hψ)).trans (integral_zero _ _)

/-! Measurability of the graph condition. This permits Fubini with a
different exceptional set of observation times for each impulse. -/

section TraceMeas

variable {A V : Type} [MeasurableSpace A] [NormedAddCommGroup V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V]

private theorem norm_meas (Ω : Set Plane) {u : A → Plane → V} (hu : Measurable (Function.uncurry u)) :
    Measurable fun r => eLpNorm (u r) 2 (dx Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  simp_rw [fun r => eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness)
    (show AEStronglyMeasurable (u r) (dx Ω) from hu.of_uncurry_left.aestronglyMeasurable)]
  exact ((hu.eNorm.pow_const (2 : ℝ≥0∞).toReal).lintegral_prod_right' (ν := dx Ω)).pow_const _

private theorem mem_meas (Ω : Set Plane) {u : A → Plane → V} (hu : Measurable (Function.uncurry u)) :
    MeasurableSet {r | MemLp (u r) 2 (dx Ω)} := by
  simp_rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  exact measurableSet_lt (norm_meas Ω hu) measurable_const

private theorem dist_meas {u : A → Field} (hu : Measurable (Function.uncurry u))
    (hv : SmoothTest Ω v) : Measurable fun r => edist (cls Ω (u r)) (cls Ω v) := by
  classical
  have hm : Measurable (Function.uncurry fun r => u r - v) :=
    hu.sub (hv.1.continuous.measurable.comp measurable_snd)
  have he : (fun r => edist (cls Ω (u r)) (cls Ω v)) = fun r =>
      if MemLp (u r) 2 (dx Ω) then eLpNorm (u r - v) 2 (dx Ω)
      else edist (0 : H Ω) (cls Ω v) := by
    funext r
    by_cases hr : MemLp (u r) 2 (dx Ω)
    · rw [ite_eq_left hr, cls_eq hr, cls_eq (test_mem hv), Lp.edist_toLp_toLp]
    · simp [cls,hr]
  rw [he]
  exact Measurable.ite (mem_meas Ω hu) (norm_meas Ω hm) measurable_const

theorem measurable_trace (Ω : Set Plane) {u : A → Field} {G : A → Force}
    (hu : Measurable (Function.uncurry u)) (hg : Measurable (Function.uncurry G)) :
    MeasurableSet {r | ZeroTrace Ω (u r) (G r)} := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  obtain ⟨S,hS,hsub,hd⟩ := TopologicalSpace.exists_countable_dense_subset (jets Ω)
  have hcl : closure (jets Ω) = closure S :=
    Subset.antisymm (closure_minimal hd isClosed_closure) (closure_mono hsub)
  have hmeas : Measurable (fun r => Metric.infEDist (jet Ω (u r) (G r)) S) := by
    refine Measurable.biInf S (f := fun x r => edist (jet Ω (u r) (G r)) x) hS ?_
    intro x hx
    obtain ⟨w,hw,rfl⟩ := hsub hx
    have hc (i : Fin 2) : Measurable (Function.uncurry fun r => col (G r) i) :=
      (measurable_pi_apply i).comp hg
    simp only [jet, Prod.edist_eq]
    exact (dist_meas hu hw).sup ((dist_meas (hc 0) (Tested.smooth_Dx hw 0)).sup
      (dist_meas (hc 1) (Tested.smooth_Dx hw 1)))
  have hij : {r | ZeroTrace Ω (u r) (G r)} = {r | MemLp (u r) 2 (dx Ω)} ∩
      {r | MemLp (G r) 2 (dx Ω)} ∩ {r | Metric.infEDist (jet Ω (u r) (G r)) S = 0} := by
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, ← Metric.mem_closure_iff_infEDist_zero, ← hcl]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,jet_mem h⟩,fun h => trace_of_jet h.1.1 h.1.2 h.2⟩
  rw [hij]
  exact ((mem_meas Ω hu).inter (mem_meas Ω hg)).inter (measurableSet_eq_fun hmeas measurable_const)

end TraceMeas

end Finn.LiftMild
