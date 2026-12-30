-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Rest
public import Finn.SmoothingSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.TranslateLimit

/-! Compactness of late time translates in Section 5. All conditions on the
weak velocity are slice-wise a.e. The continuous functions live on the
closed fluid cylinder, with the topology of uniform convergence on compacts. -/

variable {K Ω : Set Plane} {E : Field} {T : Evolution} {v V : Flow} {M : ℝ}

/-- The parabolic regularity input on the fixed exterior domain. -/
def Regular (Ω : Set Plane) (v V : Flow) : Prop :=
  (∀ s ≥ (3 : ℝ), v s =ᵐ[dx Ω] V s) ∧
  ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α (Function.uncurry V) (Ici 3 ×ˢ closure Ω)

def LateHolder (K : Set Plane) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, Start h → ∀ v, WeakSolution (exterior K a) E h 0 v →
    flowSize (exterior K a) v < ⊤ → ∃ V, Regular (exterior K a) v V

private theorem norm_radius (y : Plane) : ‖y‖ ≤ radius y := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

private theorem wake_le_ae {g : Field} (hM : 0 ≤ M) (hx : sizeX Ω g ≤ ENNReal.ofReal M) :
    ∀ᵐ y ∂volume, y ∈ far → wake y * ‖g y‖ ≤ M := by
  have h : eLpNormEssSup (fun y => wake y * ‖g y‖) (dx far) ≤ ENNReal.ofReal M :=
    eLpNormEssSup_le_eLpNorm_top.trans (le_add_self.trans hx)
  refine ae_imp_of_ae_restrict (s := far) (p := fun x => wake x * ‖g x‖ ≤ M) ?_
  filter_upwards [eNorm_ae_le_eLpNormEssSup (fun y => wake y * ‖g y‖) (dx far)] with y hy
  have hb := hy.trans h
  rw [Real.eNorm_eq_ofReal_abs] at hb
  exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff hM).mp hb)

/-- On the open part of the wake continuity removes the exceptional set. -/
private theorem far_bound (hfar : far ⊆ Ω) (hM : 0 ≤ M)
    {U : Field} (hc : ContinuousOn U (closure Ω)) (hX : sizeX Ω U ≤ ENNReal.ofReal M)
    {y : Plane} (hy : 2 < radius y) : ‖U y‖ ≤ M := by
  have ha : ∀ᵐ x ∂dx far, ‖U x‖ ≤ M := by
    have hm : MeasurableSet far := measurableSet_le measurable_const (by unfold radius; fun_prop)
    filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae (wake_le_ae hM hX)] with x hx he
    exact (le_mul_of_one_le_left (norm_nonneg _) (Far.one_le_wake hx)).trans (he hx)
  have hfar' : far ∈ 𝓝 y :=
    (show Continuous radius by unfold radius; fun_prop).continuousAt.eventually
      (le_mem_nhds hy)
  have hy' := (hc.continuousAt (mem_of_superset hfar' (hfar.trans subset_closure))).norm
  by_contra! h
  have hs : {x | M < ‖U x‖} ∩ far ∈ 𝓝 y :=
    inter_mem (hy'.eventually (lt_mem_nhds h)) hfar'
  obtain ⟨x,hx,hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds volume hs).ne'
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right ha)
  exact (show M < ‖U x‖ from hx.1).not_ge hx'

/-- No separate sup norm input is required. One fixed point in the wake
controls the remaining bounded region by the spatial Hölder estimate. -/
theorem Regular.bounded (h : Regular Ω v V) (hfar : far ⊆ Ω) (hM : 0 ≤ M)
    (hX : flowSize Ω v ≤ ENNReal.ofReal M) :
    ∃ B : ℝ, ∀ s ≥ (3 : ℝ), ∀ y ∈ closure Ω, ‖V s y‖ ≤ B := by
  obtain ⟨hr,C,α,hα,hc⟩ := h
  let z : Plane := (3,0)
  have hz : 2 < radius z := by norm_num [z, radius, Real.lt_sqrt]
  refine ⟨(C : ℝ) * (2 + ‖z‖) ^ (α : ℝ) + M, ?_⟩
  intro s hs y hy
  have hV : ContinuousOn (V s) (closure Ω) :=
    (hc.continuousOn hα).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨hs, hx⟩)
  have hB {x : Plane} (hx : 2 < radius x) := far_bound hfar hM hV
    ((LocalLimit.sizeX_congr hfar (hr s hs)).symm.le.trans (size_at hX s)) hx
  by_cases hnear : 2 < radius y
  · exact (hB hnear).trans (le_add_of_nonneg_left (by positivity))
  have hd : dist (s,y) (s,z) ≤ 2 + ‖z‖ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
    exact (norm_sub_le y z).trans (add_le_add_left ((norm_radius y).trans (le_of_not_gt hnear)) _)
  have hdiff : dist (V s y) (V s z) ≤ (C : ℝ) * (2 + ‖z‖) ^ (α : ℝ) :=
    hc.dist_le_of_le (x := (s,y)) (y := (s,z)) ⟨hs,hy⟩ ⟨hs,subset_closure (hfar hz.le)⟩ hd
  exact (norm_le_norm_sub_add (V s y) (V s z)).trans (add_le_add
    (by rwa [← dist_eq_norm]) (hB hz))

abbrev Cylinder (Ω : Set Plane) := ℝ × ↥(closure Ω)

private theorem ascoli {X : Type} [MetricSpace X] [ProperSpace X]
    (f : ℕ → C(X, Vec)) (he : UniformEquicontinuous fun n x => f n x)
    (B : ℝ) (hb : ∀ n x, ‖f n x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ U : C(X, Vec), Tendsto (f ∘ σ) atTop (𝓝 U) := by
  have emb : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := X) (β := Vec)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have eq : UniformEquicontinuous (fun g : range f => (g.val : X → Vec)) := by
    rw [Metric.uniformEquicontinuous_iff] at he ⊢
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := he ε hε
    refine ⟨δ,hδ,fun x y hxy g => ?_⟩
    obtain ⟨g,n,rfl⟩ := g
    exact hd x y hxy n
  have ht : IsCompact (closure (range f)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {s | IsCompact s}) (F := fun g : C(X, Vec) => (g : X → Vec)) (fun _ h => h) emb
    · exact fun s _ => eq.equicontinuous.equicontinuousOn s
    · intro _ _ x _
      refine ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, ?_⟩
      rintro _ ⟨n,rfl⟩
      simpa using hb n x
  obtain ⟨U,_,σ,hσ,hl⟩ := ht.tendsto_subseq (x := f) fun n => subset_closure (mem_range_self n)
  exact ⟨σ,hσ,U,hl⟩

/-- Clamp only below the onset of regularity. For fixed compact time
windows this gives the actual translates from some index onwards. -/
def shift (d : ℝ) (p : Cylinder Ω) : ℝ × Plane := (max (p.1 + d) 3, p.2.val)

private theorem shift_mem (d : ℝ) (p : Cylinder Ω) :
    shift d p ∈ Ici (3 : ℝ) ×ˢ closure Ω := ⟨le_max_right _ _, p.2.property⟩

private theorem shift_dist (d : ℝ) (p q : Cylinder Ω) :
    dist (shift d p) (shift d q) ≤ dist p q := by
  simp only [shift, Prod.dist_eq, Real.dist_eq, Subtype.dist_eq]
  exact max_le_max (by simpa using abs_max_sub_max_le_abs (p.1 + d) (q.1 + d) 3) le_rfl

private theorem equi (h : Regular Ω v V) (d : ℕ → ℝ) :
    UniformEquicontinuous (fun n (p : Cylinder Ω) => Function.uncurry V (shift (d n) p)) := by
  obtain ⟨_,_,_,hα,hc⟩ := h
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn hα) ε hε
  exact ⟨δ,hδ,fun x y hxy n => h _ (shift_mem _ _) _ (shift_mem _ _)
    ((shift_dist (d n) x y).trans_lt hxy)⟩

/-- Compact convergence on the entire cylinder uses one subsequence for
all times, including negative times. The compact-open topology is
metrizable here by the compact exhaustion of a proper metric space. -/
theorem extract (h : Regular Ω v V) (hfar : far ⊆ Ω) (hM : 0 ≤ M)
    (hX : flowSize Ω v ≤ ENNReal.ofReal M)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) :
    ∃ (σ : ℕ → ℕ) (f : ℕ → C(Cylinder Ω, Vec)) (U : C(Cylinder Ω, Vec)) (B : ℝ),
      StrictMono σ ∧ (∀ n, 3 ≤ d (σ n)) ∧
      (∀ n p, f n p = Function.uncurry V (shift (d (σ n)) p)) ∧
      (∀ n p, ‖f n p‖ ≤ B) ∧ Tendsto f atTop (𝓝 U) := by
  let : ProperSpace (closure Ω) := ProperSpace.of_isClosed isClosed_closure
  obtain ⟨B,hb⟩ := h.bounded hfar hM hX
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.eventually (eventually_ge_atTop 3))
  let e : ℕ → ℕ := fun n => N + n
  have he : StrictMono e := fun _ _ hmn => Nat.add_lt_add_left hmn _
  have hq := equi h (d ∘ e)
  let g : ℕ → C(Cylinder Ω, Vec) := fun n =>
    ⟨fun p => Function.uncurry V (shift (d (e n)) p), hq.equicontinuous.continuous n⟩
  have hg (n : ℕ) (p : Cylinder Ω) : ‖g n p‖ ≤ B :=
    hb _ (le_max_right _ _) _ p.2.property
  obtain ⟨σ,hσ,U,hu⟩ := ascoli g hq B hg
  exact ⟨e ∘ σ,g ∘ σ,U,B,he.comp hσ,fun n => hN _ (Nat.le_add_right N (σ n)),
    fun _ _ => rfl,fun n => hg (σ n),hu⟩

/-- Zero extension is used only to specify values on the body's interior. -/
def extend (f : C(Cylinder Ω, Vec)) : Flow := by
  classical
  exact fun s y => if h : y ∈ closure Ω then f (s, ⟨y,h⟩) else 0

theorem extend_apply (f : C(Cylinder Ω, Vec)) (s : ℝ) {y : Plane} (hy : y ∈ closure Ω) :
    extend f s y = f (s, ⟨y,hy⟩) := by simp [extend, hy]

theorem extend_continuous (f : C(Cylinder Ω, Vec)) (s : ℝ) :
    ContinuousOn (extend f s) (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous.comp (continuous_const (y := s) |>.prodMk
    (continuous_id (X := ↥(closure Ω)))) using 1
  exact funext fun y => extend_apply f s y.property

theorem extend_measurable (f : C(Cylinder Ω, Vec)) :
    Measurable (Function.uncurry (extend f)) := by
  classical
  let S : Set (ℝ × Plane) := Prod.snd ⁻¹' closure Ω
  have hs : MeasurableSet S := measurable_snd isClosed_closure.measurableSet
  have hc : ContinuousOn (Function.uncurry (extend f)) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let i : S → Cylinder Ω := fun x => (x.val.1,⟨x.val.2,x.property⟩)
    have hi : Continuous i := continuous_subtypeVal.fst.prodMk
      (continuous_subtypeVal.snd.subtype_mk _)
    convert f.continuous.comp hi using 1
    exact funext fun x => extend_apply f x.val.1 x.property
  have he : S.piecewise (Function.uncurry (extend f)) (fun _ => 0) =
      Function.uncurry (extend f) := by
    ext1 p
    by_cases hp : p ∈ S
    · exact piecewise_eq_of_mem _ _ _ hp
    have h' : p.2 ∉ closure Ω := hp
    simp [piecewise, hp, Function.uncurry, extend, h']
  exact he ▸ hc.measurable_piecewise continuousOn_const hs

theorem extend_slice (f : C(Cylinder Ω, Vec)) (s : ℝ) : Measurable (extend f s) :=
  (extend_measurable f).comp (measurable_const.prodMk measurable_id)

variable {f : ℕ → C(Cylinder Ω, Vec)} {U : C(Cylinder Ω, Vec)}

theorem extend_tendsto (h : Tendsto f atTop (𝓝 U)) (s : ℝ) (y : Plane) :
    Tendsto (fun n => extend (f n) s y) atTop (𝓝 (extend U s y)) := by
  by_cases hy : y ∈ closure Ω
  · simp only [extend_apply _ s hy]
    exact ((continuous_eval_const (s,(⟨y,hy⟩ : ↥(closure Ω)))).tendsto U).comp h
  · simp [extend, hy]

theorem local_slice (h : Tendsto f atTop (𝓝 U)) (s : ℝ) :
    LocalLimit.Local Ω (fun n => extend (f n) s) (extend U s) := by
  intro R _ ε hε
  let D : Set ↥(closure Ω) := Subtype.val ⁻¹' Metric.closedBall (0 : Plane) R
  have hD : IsCompact D :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
  have hl := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h _
    ((isCompact_singleton (x := s)).prod hD)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε] with n hn
  intro y hy hr
  have hy' : y ∈ closure Ω := subset_closure hy
  rw [extend_apply _ _ hy', extend_apply _ _ hy', ← dist_eq_norm, dist_comm]
  exact hn (s,⟨y,hy'⟩) ⟨rfl, Metric.mem_closedBall.mpr (by
    simpa using (norm_radius y).trans hr)⟩

/-- Lower semicontinuity applies separately to the two terms of X.
Adding the liminfs before using the common bound preserves the constant. -/
theorem sizeX_le_liminf {w : ℕ → Field} {u : Field} (Ω : Set Plane)
    (hw : ∀ n, Measurable (w n)) (hu : Measurable u)
    (hl : ∀ y, Tendsto (fun n => w n y) atTop (𝓝 (u y))) :
    sizeX Ω u ≤ liminf (fun n => sizeX Ω (w n)) atTop := by
  have hnear := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := dx (near Ω)) (p := 6)
    (f := fun n y => ‖w n y‖) (fun n => (hw n).norm.aestronglyMeasurable)
    (fun y => ‖u y‖) hu.norm.aestronglyMeasurable (ae_of_all _ fun y => (hl y).norm)
  have hW : Measurable wake := by unfold wake; fun_prop
  have hwake := Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := dx far) (p := ⊤)
    (f := fun n y => wake y * ‖w n y‖) (fun n => (hW.mul (hw n).norm).aestronglyMeasurable)
    (fun y => wake y * ‖u y‖) (hW.mul hu.norm).aestronglyMeasurable
    (ae_of_all _ fun y => (hl y).norm.const_mul (wake y))
  exact (add_le_add hnear hwake).trans (ENNReal.le_liminf_add _ _)

theorem sizeX_limit (h : Tendsto f atTop (𝓝 U)) (s : ℝ)
    (hx : ∀ n, sizeX Ω (extend (f n) s) ≤ ENNReal.ofReal M) :
    sizeX Ω (extend U s) ≤ ENNReal.ofReal M := by
  refine (sizeX_le_liminf Ω (fun n => extend_slice (f n) s) (extend_slice U s)
    (extend_tendsto h s)).trans (liminf_le_of_le (h := ?_))
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  exact hn.trans (hx n)

/-- The output before passing to the mild equation. The translates are
continued constantly to the left of time 3 in the original coordinates.
The continuous versions are given on the entire closed fluid cylinder. -/
structure Profiles (Ω : Set Plane) (v : Flow) (M : ℝ) (d : ℕ → ℝ)
    (w : ℕ → Flow) (u : Flow) : Prop where
  late : ∀ n, 3 ≤ d n
  times : Tendsto d atTop atTop
  rep : ∀ n s, v (max (s + d n) 3) =ᵐ[dx Ω] w n s
  chosen : ∃ V, Regular Ω v V ∧ ∀ n (p : Cylinder Ω),
    w n p.1 p.2.val = Function.uncurry V (shift (d n) p)
  compact : ∀ A : Set (Cylinder Ω), IsCompact A →
    TendstoUniformlyOn (fun n p => w n p.1 p.2.val) (fun p => u p.1 p.2.val) atTop A
  localSlice : ∀ s, LocalLimit.Local Ω (fun n => w n s) (u s)
  pointwise : ∀ s y, Tendsto (fun n => w n s y) atTop (𝓝 (u s y))
  meas : ∀ n, Measurable (Function.uncurry (w n))
  measLimit : Measurable (Function.uncurry u)
  cont : ∀ s, ContinuousOn (u s) (closure Ω)
  bound : ∃ B : ℝ, (∀ n s y, ‖w n s y‖ ≤ B) ∧ ∀ s y, ‖u s y‖ ≤ B
  size : ∀ n, flowSize Ω (w n) ≤ ENNReal.ofReal M
  sizeLimit : flowSize Ω u ≤ ENNReal.ofReal M

private theorem extend_bound (g : C(Cylinder Ω, Vec)) {B : ℝ} (hb : ∀ p, ‖g p‖ ≤ B)
    (s : ℝ) (y : Plane) : ‖extend g s y‖ ≤ max B 0 := by
  by_cases hy : y ∈ closure Ω
  · rw [extend_apply g s hy]
    exact (hb _).trans (le_max_left _ _)
  · simp [extend,hy]

/-- Extraction with no evolution-family or mild-closure hypotheses. -/
theorem profiles (h : Regular Ω v V) (hm : MeasurableSet Ω) (hfar : far ⊆ Ω)
    (hM : 0 ≤ M) (hX : flowSize Ω v ≤ ENNReal.ofReal M)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) :
    ∃ (σ : ℕ → ℕ) (w : ℕ → Flow) (u : Flow), StrictMono σ ∧ Profiles Ω v M (d ∘ σ) w u := by
  obtain ⟨σ,f,U,B,hσ,hlate,hf,hb,hl⟩ := extract h hfar hM hX d hd
  have hr (n : ℕ) (s : ℝ) : v (max (s + d (σ n)) 3) =ᵐ[dx Ω] extend (f n) s := by
    refine (h.1 _ (le_max_right _ _)).trans ?_
    filter_upwards [ae_restrict_mem hm] with y hy
    rw [extend_apply _ _ (subset_closure hy), hf]
    rfl
  have hx (n : ℕ) (s : ℝ) : sizeX Ω (extend (f n) s) ≤ ENNReal.ofReal M :=
    (LocalLimit.sizeX_congr hfar (hr n s)).symm.le.trans (size_at hX _)
  refine ⟨σ,fun n => extend (f n),extend U,hσ,hlate,hd.comp hσ.tendsto_atTop,hr,
    ⟨V,h,fun n p => (extend_apply (f n) p.1 p.2.property).trans (hf n p)⟩,?_,
    local_slice hl,extend_tendsto hl,fun n => extend_measurable (f n),extend_measurable U,
    extend_continuous U,?_, fun n => iSup_le (hx n),
    iSup_le (fun s => sizeX_limit hl s (fun n => hx n s))⟩
  · intro A hA
    have he (g : C(Cylinder Ω, Vec)) : (fun p : Cylinder Ω => extend g p.1 p.2.val) = g :=
      funext fun p => extend_apply g _ p.2.property
    have he' := funext fun n => he (f n)
    rw [he',he]
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hl A hA
  · refine ⟨max B 0,fun n => extend_bound _ (hb n),fun s y => ?_⟩
    exact le_of_tendsto (extend_tendsto hl s y).norm
      (Eventually.of_forall fun n => extend_bound _ (hb n) s y)

variable {d : ℕ → ℝ} {w : ℕ → Flow} {u : Flow}

theorem Profiles.meas_slice (p : Profiles Ω v M d w u) (n : ℕ) (s : ℝ) :
    Measurable (w n s) := (p.meas n).comp (measurable_const.prodMk measurable_id)

theorem Profiles.meas_limit_slice (p : Profiles Ω v M d w u) (s : ℝ) :
    Measurable (u s) := p.measLimit.comp (measurable_const.prodMk measurable_id)

theorem Profiles.boundedContinuous (p : Profiles Ω v M d w u) (s : ℝ) :
    BoundedContinuous Ω (u s) := by
  obtain ⟨B,_,hb⟩ := p.bound
  exact ⟨p.cont s,B,fun y _ => hb s y⟩

theorem Profiles.uniform (p : Profiles Ω v M d w u) (hM : 0 ≤ M) (s : ℝ) :
    Tendsto (fun n => eLpNorm (w n s - u s) ⊤ (dx Ω)) atTop (𝓝 0) :=
  LocalLimit.uniform hM (fun n => size_at (p.size n) s) (size_at p.sizeLimit s)
    (fun n => (p.meas_slice n s).aestronglyMeasurable)
    (p.meas_limit_slice s).aestronglyMeasurable (p.localSlice s)

/-- The clamp vanishes simultaneously on any time interval bounded below. -/
theorem Profiles.eventually_rep (p : Profiles Ω v M d w u) (s : ℝ) :
    ∀ᶠ n in atTop, ∀ r ≥ s, v (r + d n) =ᵐ[dx Ω] w n r := by
  filter_upwards [p.times.eventually (eventually_ge_atTop (3-s))] with n hn
  intro r hr
  simpa only [max_eq_left (show 3 ≤ r + d n by linarith)] using p.rep n r

theorem Profiles.zero_rep (p : Profiles Ω v M d w u) (n : ℕ) :
    v (d n) =ᵐ[dx Ω] w n 0 := by
  simpa only [zero_add,max_eq_left (p.late n)] using p.rep n 0

/-- A single integrable majorant for the powers of the differences.
The fourth wake moment suffices for every integer exponent at least four. -/
private theorem domination (p : Profiles Ω v M d w u) (hM : 0 ≤ M)
    {q : ℕ} (hq : 4 ≤ q) :
    ∃ G : Plane → ℝ≥0∞, (∫⁻ y, G y ∂dx Ω) ≠ ⊤ ∧ ∀ n s,
      (fun y => ‖(w n s - u s) y‖ₑ ^ q) ≤ᵐ[dx Ω] G := by
  classical
  obtain ⟨B,hb,hb'⟩ := p.bound
  let A := (disk 2).indicator (fun _ => ENNReal.ofReal (2*B) ^ q)
  let W := far.indicator (fun y => ENNReal.ofReal ((wake y ^ 4)⁻¹))
  have ha : (∫⁻ y, A y) < ⊤ := by
    have hm : MeasurableSet (disk 2) := measurableSet_lt (by unfold radius; fun_prop) measurable_const
    unfold A
    rw [lintegral_indicator hm, setLIntegral_const]
    exact ENNReal.mul_lt_top (by finiteness)
      ((Compact.volume_disk_le _).trans_lt (by finiteness))
  have hw : (∫⁻ y, W y) < ⊤ := by
    have hm : MeasurableSet far := measurableSet_le measurable_const (by unfold radius; fun_prop)
    unfold W
    rw [lintegral_indicator hm]
    exact (lintegral_mono_set (fun _ hy => Far.one_le_wake hy)).trans_lt
      ((WakeMass.lintegral_wake_inv_four_ge one_pos).trans_lt ENNReal.ofReal_lt_top)
  let L := ENNReal.ofReal (2*M) ^ q
  refine ⟨fun y => A y + L * W y, ?_, ?_⟩
  · have hmeas : Measurable A :=
      measurable_const.indicator (measurableSet_lt (by unfold radius; fun_prop) measurable_const)
    refine ne_of_lt ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_)
    rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ (by unfold L; finiteness)]
    exact ENNReal.add_lt_top.mpr ⟨ha, ENNReal.mul_lt_top (by unfold L; finiteness) hw⟩
  intro n s
  refine ae_restrict_of_ae ?_
  filter_upwards [wake_le_ae hM (size_at (p.size n) s),wake_le_ae hM (size_at p.sizeLimit s)]
    with y hy hy'
  rw [Pi.sub_apply, ← ofReal_norm]
  have hdiff := norm_sub_le (w n s y) (u s y)
  by_cases h : y ∈ far
  · refine le_add_left ?_
    unfold W L
    rw [indicator_of_mem h]
    have hw := Far.one_le_wake h
    have hwp := zero_lt_one.trans_le hw
    have he : ‖w n s y - u s y‖ ≤ (2*M) * (wake y)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hwp, mul_comm]
      refine (mul_le_mul_of_nonneg_left hdiff hwp.le).trans ?_
      rw [mul_add, two_mul]
      exact add_le_add (hy h) (hy' h)
    refine (pow_le_pow_left (ENNReal.ofReal_le_ofReal he) q).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), mul_pow, ← ENNReal.ofReal_pow (inv_nonneg.mpr hwp.le), inv_pow]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hw hq))) _
  · refine le_add_right ?_
    unfold A
    rw [indicator_of_mem (show y ∈ disk 2 from (show radius y < 2 from lt_of_not_ge h))]
    exact pow_le_pow_left (ENNReal.ofReal_le_ofReal
      (hdiff.trans (by rw [two_mul]; exact add_le_add (hb n s y) (hb' s y)))) q

/-- In particular both the L⁴ and L⁶ limits in the convergence paragraph
hold on the full exterior domain, at every fixed translated time. -/
theorem Profiles.strong (p : Profiles Ω v M d w u) (hM : 0 ≤ M) (s : ℝ)
    {q : ℕ} (hq : 4 ≤ q) :
    Tendsto (fun n => eLpNorm (w n s - u s) q (dx Ω)) atTop (𝓝 0) := by
  have hq' : 0 < q := by omega
  obtain ⟨G,hG,hb⟩ := domination p hM hq
  have hm (n : ℕ) : Measurable (w n s - u s) := (p.meas_slice n s).sub (p.meas_limit_slice s)
  have ht : Tendsto (fun n => ∫⁻ y, ‖(w n s - u s) y‖ₑ ^ q ∂dx Ω) atTop (𝓝 0) := by
    have hz : (∫⁻ _ : Plane, (0 : ℝ≥0∞) ∂dx Ω) = 0 := by simp
    rw [← hz]
    refine tendsto_lintegral_of_dominated_convergence G (fun n => (hm n).eNorm.pow_const q)
      (fun n => hb n s) hG (ae_of_all _ fun y => ?_)
    simpa only [Pi.sub_apply, sub_self, eNorm_zero, ENNReal.rpow_natCast, zero_pow hq'.ne']
      using ((p.pointwise s y).sub_const (u s y)).eNorm.ennrpow_const (q : ℝ)
  have hp : (q : ℝ≥0∞) ≠ 0 := by positivity
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp (by finiteness)
    ((hm _).aestronglyMeasurable), ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  simpa only [ENNReal.zero_rpow_of_pos (show 0 < 1 / (q : ℝ) by positivity)] using
    ht.ennrpow_const (1 / (q : ℝ))

theorem Profiles.solenoidal {h : Speed} (p : Profiles Ω v M d w u) (hh : Start h)
    (hv : WeakSolution Ω E h 0 v) (n : ℕ) (s : ℝ) : Solenoidal Ω (w n s + E) := by
  let r := max (s + d n) 3
  have hr : 3 ≤ r := le_max_right _ _
  have hs := hv.2.2.1 r (by linarith)
  rw [hh.2.2.2 r (by linarith), one_smul] at hs
  intro φ hφ
  rw [← hs φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [p.rep n s] with y hy
  simp only [Pi.add_apply, r, hy]

theorem Profiles.solenoidal_limit {h : Speed} (p : Profiles Ω v M d w u) (hE : Lift E)
    (hh : Start h) (hv : WeakSolution Ω E h 0 v) (s : ℝ) : Solenoidal Ω (u s + E) := by
  intro φ hφ
  obtain ⟨B,hb,_⟩ := p.bound
  let test (g : Field) (y : Plane) := ∑ i, (g + E) y i * Dx i φ y
  let bound (y : Plane) := ∑ i, (B + ‖E y‖) * ‖Dx i φ y‖
  have hc (i : Fin 2) : Continuous (Dx i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable bound (dx Ω) := by
    refine (show Integrable bound volume from ?_).restrict
    refine integrable_finsetSum _ fun i _ => ?_
    have hD : HasCompactSupport (Dx i φ) := hφ.2.1.fderiv_apply ℝ (axis i)
    exact ((continuous_const.add hE.1.continuous.norm).mul (hc i).norm).integrable_of_hasCompactSupport
      (hD.norm.mul_left)
  have hm (n : ℕ) : Measurable (test (w n s)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have he : Continuous (fun x : Vec => x i) := by fun_prop
    exact (he.measurable.comp ((p.meas_slice n s).add hE.1.continuous.measurable)).mul
      (hc i).measurable
  have ht : Tendsto (fun n => ∫ y, test (w n s) y ∂dx Ω) atTop
      (𝓝 (∫ y, test (u s) y ∂dx Ω)) := by
    refine tendsto_integral_of_dominated_convergence bound (fun n => (hm n).aestronglyMeasurable)
      hi (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ i).trans
        ((norm_add_le _ _).trans (add_le_add_left (hb n s y) _))) (norm_nonneg _)
    · refine tendsto_finsetSum _ fun i _ => ?_
      have he : Continuous (fun x : Vec => x i) := by fun_prop
      exact ((he.tendsto _).comp ((p.pointwise s y).add_const (E y))).mul_const _
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (p.solenoidal hh hv n s φ hφ).symm)

theorem four_of_size {g : Field} (hm : Measurable g) (hx : sizeX Ω g ≤ ENNReal.ofReal M) :
    eLpNorm g 4 (dx Ω) ≤ 4 * ENNReal.ofReal M :=
  (Smoothing.four_le_sizeX hm.aestronglyMeasurable).trans (mul_le_mul_right hx _)

theorem Profiles.four (p : Profiles Ω v M d w u) (n : ℕ) (s : ℝ) : MemLp (w n s) 4 (dx Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    ((four_of_size (p.meas_slice n s) (size_at (p.size n) s)).trans_lt (by finiteness))

theorem Profiles.four_limit (p : Profiles Ω v M d w u) (s : ℝ) : MemLp (u s) 4 (dx Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    ((four_of_size (p.meas_limit_slice s) (size_at p.sizeLimit s)).trans_lt (by finiteness))

/-- Only equation (9), including integrability of its tested terms, is
left to pass to the limit in this formulation. -/
def MildClosure (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, Start h → ∀ v, WeakSolution (exterior K a) E h 0 v →
    ∀ M : ℝ, 0 ≤ M → flowSize (exterior K a) v ≤ ENNReal.ofReal M →
    ∀ d w u, Profiles (exterior K a) v M d w u →
      (whole a unitDrive u (negativeProduct u u) 1).Duhamel K T E

theorem Profiles.entire {a : ℝ} {h : Speed} (p : Profiles (exterior K a) v M d w u)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hE : Lift E) (hh : Start h)
    (hv : WeakSolution (exterior K a) E h 0 v)
    (hd : (whole a unitDrive u (negativeProduct u u) 1).Duhamel K T E) :
    Entire K T E a u := by
  refine ⟨⟨ha,⟨zero_le_one,le_rfl⟩,⟨Or.inl rfl, Or.inl fun _ => rfl⟩,
    p.measLimit.aestronglyMeasurable, ?_,?_,?_,?_,hd⟩,
    fun s => (p.meas_limit_slice s).aestronglyMeasurable⟩
  · have hc : Continuous (fun x : Vec => fun i : Fin 2 => x i • x) := by fun_prop
    exact (hc.measurable.comp p.measLimit).neg.aestronglyMeasurable
  · intro s _
    change Solenoidal _ (u s + ((1 : ℝ) * 1) • E)
    rw [one_mul,one_smul]
    exact p.solenoidal_limit hE hh hv s
  · exact lt_of_le_of_lt (b := 4 * ENNReal.ofReal M)
      (iSup₂_le fun s _ => four_of_size (p.meas_limit_slice s) (size_at p.sizeLimit s)) (by finiteness)
  · exact (negativeProduct_bound K a unitDrive u u u 1).trans_lt
      (ENNReal.mul_lt_top (p.sizeLimit.trans_lt ENNReal.ofReal_lt_top)
        (p.sizeLimit.trans_lt ENNReal.ofReal_lt_top))

/-- Section 5 extraction from late-time Hölder regularity and mild closure. -/
theorem translateCompactness (hK : Body K) (hE : Lift E) (hreg : LateHolder K E)
    (hclose : MildClosure K T E) : TranslateCompactness K T E := by
  intro a ha h hh v hv M hM hX t _ ht
  obtain ⟨V,hV⟩ := hreg a ha h hh v hv (hX.trans_lt ENNReal.ofReal_lt_top)
  have hm : MeasurableSet (exterior K a) :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by
      fun_prop)).isClosed.measurableSet.compl
  obtain ⟨σ,w,u,hσ,p⟩ := profiles hV hm (Far.far_subset_exterior hK ha) hM hX t ht
  exact ⟨σ,u,fun n => w n 0,hσ,
    p.entire ha hE hh hv (hclose a ha h hh v hv M hM hX _ _ _ p),
    p.boundedContinuous 0,p.zero_rep,p.sizeLimit,p.localSlice 0⟩

/-- The exact time translates of a single continuous representative
converge uniformly on every compact subset of the closed cylinder. -/
theorem Profiles.translates (p : Profiles Ω v M d w u) :
    ∃ V, Regular Ω v V ∧ ∀ A : Set (Cylinder Ω), IsCompact A →
      TendstoUniformlyOn (fun n x => V (x.1 + d n) x.2.val) (fun x => u x.1 x.2.val) atTop A := by
  obtain ⟨V,hV,he⟩ := p.chosen
  refine ⟨V,hV,fun A hA => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨s,hs⟩ := (hA.image continuous_fst).bddBelow
  filter_upwards [p.times.eventually (eventually_ge_atTop (3-s)),
    Metric.tendstoUniformlyOn_iff.mp (p.compact A hA) ε hε] with n hn h
  intro x hx
  have hxs : s ≤ x.1 := hs (mem_image_of_mem Prod.fst hx)
  have hlate : 3 ≤ x.1 + d n := by linarith
  have ht := h x hx
  rw [he,shift,Function.uncurry_apply_pair,max_eq_left hlate] at ht
  exact ht

/-- The limit has the same uniform Hölder modulus as the clamped
representatives on the full cylinder, including the boundary. -/
theorem Profiles.holder (p : Profiles Ω v M d w u) :
    ∃ C α : ℝ≥0, 0 < α ∧
      (∀ n, HolderWith C α (fun x : Cylinder Ω => w n x.1 x.2.val)) ∧
      HolderWith C α (fun x : Cylinder Ω => u x.1 x.2.val) := by
  obtain ⟨V,⟨_,C,α,hα,hc⟩,he⟩ := p.chosen
  have hw (n : ℕ) : HolderWith C α (fun x : Cylinder Ω => w n x.1 x.2.val) := by
    intro x y
    dsimp only
    rw [he n x,he n y]
    apply hc.edist_le_of_le (shift_mem _ _) (shift_mem _ _)
    rw [edist_dist,edist_dist]
    exact ENNReal.ofReal_le_ofReal (shift_dist _ _ _)
  refine ⟨C,α,hα,hw,fun x y => ?_⟩
  exact le_of_tendsto ((p.pointwise x.1 x.2.val).edist (p.pointwise y.1 y.2.val))
    (Eventually.of_forall fun n => hw n x y)

/-- Slice convergence in the original a.e. class for the three exponents
used by the paper, and more generally all integer exponents at least four. -/
theorem Profiles.translated_norm (p : Profiles Ω v M d w u) (hM : 0 ≤ M)
    (s : ℝ) {q : ℝ≥0∞} (hq : q = ⊤ ∨ ∃ k : ℕ, 4 ≤ k ∧ q = k) :
    Tendsto (fun n => eLpNorm (v (s + d n) - u s) q (dx Ω)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => eLpNorm (w n s - u s) q (dx Ω)) atTop (𝓝 0) := by
    rcases hq with rfl | ⟨k,hk,rfl⟩
    · exact p.uniform hM s
    · exact p.strong hM s hk
  refine ht.congr' ?_
  filter_upwards [p.eventually_rep s] with n hn
  exact eLpNorm_congr_ae ((hn s le_rfl).symm.sub EventuallyEq.rfl)

end Finn.TranslateLimit
