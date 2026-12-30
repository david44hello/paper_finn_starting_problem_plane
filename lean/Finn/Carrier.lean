-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestSpace
public import Finn.Far

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Carrier

/-!
## The trial space in Section 5

Interface for a set Ω containing far. Measurability is for the completed
measures as in Trajectory.Solution. No equation is imposed on trial fields.

* X Ω : Type, with NormedAddCommGroup and NormedSpace ℝ instances
* complete (hfar : far ⊆ Ω) : CompleteSpace (X Ω)
* rep (x : X Ω) : Flow
* rep_mem (x : X Ω) : Mem Ω (rep x)
* norm_eq (x : X Ω) : flowSize Ω (rep x) = ENNReal.ofReal ‖x‖
* mk (hfar : far ⊆ Ω) (v : Flow) (hv : Mem Ω v) : X Ω
* rep_mk (hfar : far ⊆ Ω) (v : Flow) (hv : Mem Ω v) (t : ℝ) :
    rep (mk hfar v hv) t =ᵐ[dx Ω] v t
* rep_add (x y : X Ω) (t : ℝ) : rep (x + y) t =ᵐ[dx Ω] rep x t + rep y t
* rep_smul (c : ℝ) (x : X Ω) (t : ℝ) : rep (c • x) t =ᵐ[dx Ω] c • rep x t
* ext (hfar : far ⊆ Ω) {x y : X Ω} (h : ∀ t, rep x t =ᵐ[dx Ω] rep y t) : x = y

For Borel measurability, Borel.X has the same interface with hfar
explicit in Borel.norm_eq. Borel.recover accepts functions measurable
on ℝ × Ω, with no requirements on their values outside Ω.
-/

structure Mem (Ω : Set Plane) (v : Flow) : Prop where
  joint : AEStronglyMeasurable (Function.uncurry v) (volume.prod (dx Ω))
  slice : ∀ t, AEStronglyMeasurable (v t) (dx Ω)
  rest : ∀ t ≤ 0, v t = 0
  finite : flowSize Ω v < ⊤

variable {Ω : Set Plane}

private theorem near_meas {u : Field} (hu : AEStronglyMeasurable u (dx Ω)) :
    AEStronglyMeasurable u (dx (near Ω)) :=
  hu.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)

theorem far_meas (hfar : far ⊆ Ω) {u : Field} (hu : AEStronglyMeasurable u (dx Ω)) :
    AEStronglyMeasurable u (dx far) :=
  hu.mono_measure (Measure.restrict_mono hfar le_rfl)

private def weighted (u : Field) : Field := fun y => wake y • u y

private theorem weighted_meas {u : Field} (hu : AEStronglyMeasurable u (dx far)) :
    AEStronglyMeasurable (weighted u) (dx far) := by
  have hw : Measurable wake := by unfold wake; fun_prop
  exact hw.aestronglyMeasurable.smul hu

private theorem size_eq {u : Field} (hu : AEStronglyMeasurable u (dx Ω))
    (hf : AEStronglyMeasurable u (dx far)) :
    sizeX Ω u = eLpNorm u 6 (dx (near Ω)) + eLpNorm (weighted u) ⊤ (dx far) := by
  have hw : (fun y => wake y * ‖u y‖) = (fun y => ‖weighted u y‖) := by
    funext y
    have h : 0 ≤ wake y := add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    rw [weighted, norm_smul, Real.norm_of_nonneg h]
  unfold sizeX xSlice
  rw [hw]
  exact congrArg₂ (· + ·) (eLpNorm_norm u (near_meas hu))
    (eLpNorm_norm _ (weighted_meas hf))

private theorem flow_add {u v : Flow}
    (hu : ∀ t, AEStronglyMeasurable (u t) (dx Ω))
    (hv : ∀ t, AEStronglyMeasurable (v t) (dx Ω))
    (hu' : ∀ t, AEStronglyMeasurable (u t) (dx far))
    (hv' : ∀ t, AEStronglyMeasurable (v t) (dx far)) :
    flowSize Ω (u + v) ≤ flowSize Ω u + flowSize Ω v := by
  refine iSup_le fun t => le_trans ?_ (add_le_add
    (le_iSup (fun s => sizeX Ω (u s)) t) (le_iSup (fun s => sizeX Ω (v s)) t))
  have hw : weighted (u t + v t) = weighted (u t) + weighted (v t) :=
    funext fun y => smul_add (wake y) (u t y) (v t y)
  rw [Pi.add_apply, size_eq ((hu t).add (hv t)) ((hu' t).add (hv' t)),
    size_eq (hu t) (hu' t), size_eq (hv t) (hv' t), hw, add_add_add_comm]
  exact add_le_add (eLpNorm_add_le (by norm_num)) (eLpNorm_add_le le_top)

theorem flow_smul (Ω : Set Plane) (c : ℝ) (v : Flow) :
    flowSize Ω (c • v) = ENNReal.ofReal ‖c‖ * flowSize Ω v := by
  unfold flowSize sizeX
  simp only [Pi.smul_apply, norm_smul, xSlice_const_mul, abs_of_nonneg (norm_nonneg c),
    ENNReal.mul_iSup]

theorem flow_zero (Ω : Set Plane) : flowSize Ω 0 = 0 := by
  simp [flowSize, sizeX, xSlice]

/-- The additional far measurability follows from slice measurability whenever
the full wake lies in Ω. It makes the seminorm available without a typeclass
hypothesis on the domain. -/
def trial (Ω : Set Plane) : Submodule ℝ Flow where
  carrier := {v | Mem Ω v ∧ ∀ t, AEStronglyMeasurable (v t) (dx far)}
  zero_mem' := by
    refine ⟨⟨?_, fun t => aestronglyMeasurable_zero, fun _ _ => rfl, ?_⟩,
      fun t => aestronglyMeasurable_zero⟩
    · exact aestronglyMeasurable_zero
    · rw [flow_zero]; exact ENNReal.zero_lt_top
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨⟨hu.joint.add hv.joint, fun t => (hu.slice t).add (hv.slice t), ?_,
      (flow_add hu.slice hv.slice hu' hv').trans_lt
        (ENNReal.add_lt_top.mpr ⟨hu.finite, hv.finite⟩)⟩, fun t => (hu' t).add (hv' t)⟩
    intro t ht
    rw [Pi.add_apply, hu.rest t ht, hv.rest t ht, zero_add]
  smul_mem' := by
    rintro c u ⟨hu, hu'⟩
    refine ⟨⟨hu.joint.const_smul c, fun t => (hu.slice t).const_smul c, ?_, ?_⟩,
      fun t => (hu' t).const_smul c⟩
    · intro t ht
      rw [Pi.smul_apply, hu.rest t ht, smul_zero]
    · rw [flow_smul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.finite

/-- Use the topology of the flow seminorm on this copy of the submodule. -/
def Raw (Ω : Set Plane) := ↥(trial Ω)

instance : AddCommGroup (Raw Ω) := inferInstanceAs (AddCommGroup ↥(trial Ω))
instance : Module ℝ (Raw Ω) := inferInstanceAs (Module ℝ ↥(trial Ω))

def Raw.val (v : Raw Ω) : Flow := (show ↥(trial Ω) from v).val

theorem Raw.mem (v : Raw Ω) : Mem Ω v.val := (show ↥(trial Ω) from v).property.1

theorem Raw.far (v : Raw Ω) : ∀ t, AEStronglyMeasurable (v.val t) (dx Finn.far) :=
  (show ↥(trial Ω) from v).property.2

def rawSeminorm (Ω : Set Plane) : AddGroupSeminorm (Raw Ω) where
  toFun v := (flowSize Ω v.val).toReal
  map_zero' := by change (flowSize Ω 0).toReal = 0; rw [flow_zero, ENNReal.toReal_zero]
  add_le' u v := by
    rw [← ENNReal.toReal_add u.mem.finite.ne v.mem.finite.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨u.mem.finite.ne, v.mem.finite.ne⟩)
      (flow_add u.mem.slice v.mem.slice u.far v.far)
  neg' u := by
    change (flowSize Ω (-u.val)).toReal = _
    simp [flowSize, sizeX]

instance : SeminormedAddCommGroup (Raw Ω) :=
  (rawSeminorm Ω).toSeminormedAddCommGroup

instance : NormedSpace ℝ (Raw Ω) where
  norm_smul_le c u := by
    change (flowSize Ω (c • u.val)).toReal ≤ ‖c‖ * (flowSize Ω u.val).toReal
    rw [flow_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c)]

abbrev X (Ω : Set Plane) : Type := SeparationQuotient (Raw Ω)

def chooseRaw (x : X Ω) : Raw Ω := (SeparationQuotient.surjective_mk x).choose

private theorem choose_spec (x : X Ω) : SeparationQuotient.mk (chooseRaw x) = x :=
  (SeparationQuotient.surjective_mk x).choose_spec

def rep (x : X Ω) : Flow := (chooseRaw x).val

theorem rep_mem (x : X Ω) : Mem Ω (rep x) := (chooseRaw x).mem

theorem raw_norm (v : Raw Ω) : flowSize Ω v.val = ENNReal.ofReal ‖v‖ :=
  (ENNReal.ofReal_toReal v.mem.finite.ne).symm

theorem norm_eq (x : X Ω) : flowSize Ω (rep x) = ENNReal.ofReal ‖x‖ := by
  unfold rep
  rw [raw_norm, ← SeparationQuotient.norm_mk, choose_spec]

def toRaw (hfar : far ⊆ Ω) (v : Flow) (hv : Mem Ω v) : Raw Ω :=
  (⟨v, hv, fun t => far_meas hfar (hv.slice t)⟩ : ↥(trial Ω))

def mk (hfar : far ⊆ Ω) (v : Flow) (hv : Mem Ω v) : X Ω :=
  SeparationQuotient.mk (toRaw hfar v hv)

private theorem ae_zero {u : Field} (h : sizeX Ω u = 0) : u =ᵐ[dx Ω] 0 := by
  unfold sizeX xSlice at h
  obtain ⟨hn, hf⟩ := add_eq_zero.mp h
  have hn' := (eLpNorm_eq_zero_iff (by norm_num : (6 : ℝ≥0∞) ≠ 0)).mp hn
  have hf' := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp hf
  have hs : Ω ⊆ near Ω ∪ far := by
    intro y hy
    rcases lt_or_ge (radius y) 2 with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h
  apply ae_restrict_of_ae_restrict_of_subset hs
  rw [ae_restrict_union_iff]
  constructor
  · filter_upwards [hn'] with y hy
    exact norm_eq_zero.mp hy
  · have hm : MeasurableSet far := measurableSet_le measurable_const (by unfold radius; fun_prop)
    filter_upwards [hf', ae_restrict_mem hm] with y hy hyf
    have hw : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hyf)
    exact norm_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hw.ne')

private theorem raw_ae {u v : Raw Ω} (h : SeparationQuotient.mk u = SeparationQuotient.mk v)
    (t : ℝ) : u.val t =ᵐ[dx Ω] v.val t := by
  have hz : flowSize Ω (u - v).val = 0 := by
    rw [raw_norm, ← SeparationQuotient.norm_mk, SeparationQuotient.mk_sub, h,
      sub_self, norm_zero, ENNReal.ofReal_zero]
  have ht := le_iSup (fun s => sizeX Ω ((u - v).val s)) t
  have hm := ae_zero (nonpos_iff_eq_zero.mp (ht.trans hz.le))
  filter_upwards [hm] with y hy
  exact sub_eq_zero.mp hy

theorem rep_mk (hfar : far ⊆ Ω) (v : Flow) (hv : Mem Ω v) (t : ℝ) :
    rep (mk hfar v hv) t =ᵐ[dx Ω] v t :=
  raw_ae (v := toRaw hfar v hv) (choose_spec (mk hfar v hv)) t

theorem rep_add (x y : X Ω) (t : ℝ) :
    rep (x + y) t =ᵐ[dx Ω] rep x t + rep y t := by
  apply raw_ae (u := chooseRaw (x + y)) (v := chooseRaw x + chooseRaw y)
  rw [SeparationQuotient.mk_add, choose_spec, choose_spec, choose_spec]

theorem rep_sub (x y : X Ω) (t : ℝ) :
    rep (x - y) t =ᵐ[dx Ω] rep x t - rep y t := by
  apply raw_ae (u := chooseRaw (x - y)) (v := chooseRaw x - chooseRaw y)
  rw [SeparationQuotient.mk_sub, choose_spec, choose_spec, choose_spec]

theorem rep_smul (c : ℝ) (x : X Ω) (t : ℝ) :
    rep (c • x) t =ᵐ[dx Ω] c • rep x t := by
  apply raw_ae (u := chooseRaw (c • x)) (v := c • chooseRaw x)
  rw [SeparationQuotient.mk_smul, choose_spec, choose_spec]

theorem rep_zero (t : ℝ) : rep (0 : X Ω) t =ᵐ[dx Ω] 0 :=
  raw_ae (v := 0) (choose_spec (0 : X Ω)) t

theorem flow_congr (hfar : far ⊆ Ω) {u v : Flow} (h : ∀ t, u t =ᵐ[dx Ω] v t) :
    flowSize Ω u = flowSize Ω v := by
  apply iSup_congr
  intro t
  have hn : u t =ᵐ[dx (near Ω)] v t :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left (h t)
  have hf : u t =ᵐ[dx far] v t := ae_restrict_of_ae_restrict_of_subset hfar (h t)
  unfold sizeX xSlice
  refine congrArg₂ (· + ·) (eLpNorm_congr_ae ?_) (eLpNorm_congr_ae ?_)
  · filter_upwards [hn] with y hy
    rw [hy]
  · filter_upwards [hf] with y hy
    rw [hy]

theorem dist_eq (x y : X Ω) :
    flowSize Ω (rep x - rep y) = ENNReal.ofReal (dist x y) := by
  rw [dist_eq_norm, ← choose_spec x, ← choose_spec y, ← SeparationQuotient.mk_sub,
    SeparationQuotient.norm_mk, choose_spec, choose_spec]
  exact raw_norm (chooseRaw x - chooseRaw y)

theorem ext (hfar : far ⊆ Ω) {x y : X Ω} (h : ∀ t, rep x t =ᵐ[dx Ω] rep y t) :
    x = y := by
  have he : ∀ t, (rep x - rep y) t =ᵐ[dx Ω] (0 : Flow) t := by
    intro t
    filter_upwards [h t] with z hz
    exact sub_eq_zero.mpr hz
  have hz := flow_congr hfar he
  rw [dist_eq, flow_zero, ENNReal.ofReal_eq_zero] at hz
  exact dist_le_zero.mp hz

theorem mk_rep (hfar : far ⊆ Ω) (x : X Ω) : mk hfar (rep x) (rep_mem x) = x :=
  ext hfar (rep_mk hfar _ _)

theorem mk_eq_mk_iff (hfar : far ⊆ Ω) {u v : Flow} (hu : Mem Ω u) (hv : Mem Ω v) :
    mk hfar u hu = mk hfar v hv ↔ ∀ t, u t =ᵐ[dx Ω] v t := by
  constructor
  · intro h t
    apply (rep_mk hfar u hu t).symm.trans
    rw [h]
    exact rep_mk hfar v hv t
  · intro h
    exact ext hfar fun t => (rep_mk hfar u hu t).trans ((h t).trans (rep_mk hfar v hv t).symm)

theorem norm_mk (hfar : far ⊆ Ω) (v : Flow) (hv : Mem Ω v) :
    flowSize Ω v = ENNReal.ofReal ‖mk hfar v hv‖ :=
  (flow_congr hfar (rep_mk hfar v hv)).symm.trans (norm_eq _)

/-- The quotient also accepts initial rest prescribed only up to a
spatial null set for each nonpositive time. -/
theorem recover (hfar : far ⊆ Ω) (v : Flow)
    (hj : AEStronglyMeasurable (Function.uncurry v) (volume.prod (dx Ω)))
    (hs : ∀ t, AEStronglyMeasurable (v t) (dx Ω))
    (hr : ∀ t ≤ 0, v t =ᵐ[dx Ω] 0) (hf : flowSize Ω v < ⊤) :
    ∃ x : X Ω, ∀ t, rep x t =ᵐ[dx Ω] v t := by
  let D : Set (ℝ × Plane) := Prod.fst ⁻¹' Ioi 0
  let w := Function.curry (D.indicator (Function.uncurry v))
  have he (t : ℝ) : w t =ᵐ[dx Ω] v t := by
    rcases lt_or_ge 0 t with h | h
    · exact ae_of_all _ fun y => indicator_of_mem (show (t, y) ∈ D from h) _
    · apply EventuallyEq.trans _ (hr t h).symm
      exact ae_of_all _ fun y => indicator_of_notMem (show (t, y) ∉ D from h.not_gt) _
  have hw : Mem Ω w := by
    refine ⟨hj.indicator (measurable_fst measurableSet_Ioi),
      fun t => (hs t).congr (he t).symm, ?_, (flow_congr hfar he).trans_lt hf⟩
    intro t ht
    exact funext fun y => indicator_of_notMem (show (t, y) ∉ D from ht.not_gt) _
  exact ⟨mk hfar w hw, fun t => (rep_mk hfar w hw t).trans (he t)⟩

/-! ### Completeness

Use the same pointwise limit operation for both measurability assertions.
Replacing a joint function by an a.e. equal measurable version before
taking its slices could change the result at an exceptional time. -/

private theorem measurable_limit {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → Vec} (hf : ∀ n, AEStronglyMeasurable (f n) μ) :
    AEStronglyMeasurable (fun y => limUnder atTop (fun n => f n y)) μ := by
  let g := fun n => (hf n).mk (f n)
  have hg : ∀ n, StronglyMeasurable (g n) := fun n => (hf n).stronglyMeasurable_mk
  apply (StronglyMeasurable.limUnder (l := atTop) hg).aestronglyMeasurable.congr
  have he : ∀ᵐ y ∂μ, ∀ n, f n y = g n y := ae_all_iff.mpr fun n => (hf n).ae_eq_mk
  filter_upwards [he] with y hy
  exact congrArg (limUnder atTop) (funext fun n => (hy n).symm)

private def limitFlow (f : ℕ → Flow) : Flow :=
  fun t y => limUnder atTop (fun n => f n t y)

private theorem limit_rest {f : ℕ → Flow} (hf : ∀ n, Mem Ω (f n)) :
    ∀ t ≤ 0, limitFlow f t = 0 := by
  intro t ht
  funext y
  have he : (fun n => f n t y) = fun _ : ℕ => (0 : Vec) :=
    funext fun n => congrFun ((hf n).rest t ht) y
  unfold limitFlow
  rw [he]
  exact tendsto_const_nhds.limUnder_eq

private theorem far_le {u : Field} (hu : AEStronglyMeasurable u (dx far)) :
    eLpNorm u ⊤ (dx far) ≤ sizeX Ω u := by
  have hm : MeasurableSet far := measurableSet_le measurable_const (by unfold radius; fun_prop)
  unfold sizeX xSlice
  refine le_trans (eLpNorm_mono_ae_real hu ?_) le_add_self
  filter_upwards [ae_restrict_mem hm] with y hy
  exact le_mul_of_one_le_left (norm_nonneg _) (Far.one_le_wake hy)

private theorem near_le {u : Field} (hu : AEStronglyMeasurable u (dx Ω)) :
    eLpNorm u 6 (dx (near Ω)) ≤ sizeX Ω u := by
  rw [← eLpNorm_norm u (near_meas hu)]
  exact le_self_add

private theorem slice_limit (hfar : far ⊆ Ω) {f : ℕ → Flow} (hf : ∀ n, Mem Ω (f n))
    {B : ℕ → ℝ≥0∞} (hB : ∑' n, B n ≠ ⊤)
    (hc : ∀ N n m : ℕ, N ≤ n → N ≤ m → flowSize Ω (f n - f m) < B N)
    (t : ℝ) : ∀ᵐ y ∂dx Ω, Tendsto (fun n => f n t y) atTop (𝓝 (limitFlow f t y)) := by
  have hsize (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      sizeX Ω (f n t - f m t) < B N :=
    (le_iSup (fun s => sizeX Ω ((f n - f m) s)) t).trans_lt (hc N n m hn hm)
  have hnear := Lp.ae_tendsto_of_cauchy_eLpNorm (f := fun n => f n t) (p := 6)
    (fun n => near_meas ((hf n).slice t)) (by norm_num) hB
    (fun N n m hn hm => (near_le (((hf n).slice t).sub ((hf m).slice t))).trans_lt
      (hsize N n m hn hm))
  have houter := Lp.ae_tendsto_of_cauchy_eLpNorm (f := fun n => f n t) (p := ⊤)
    (fun n => far_meas hfar ((hf n).slice t)) le_top hB
    (fun N n m hn hm => (far_le (Ω := Ω) (far_meas hfar
      (((hf n).slice t).sub ((hf m).slice t)))).trans_lt (hsize N n m hn hm))
  have he : near Ω ∪ far = Ω := by
    refine Subset.antisymm (union_subset inter_subset_left hfar) fun y hy => ?_
    rcases lt_or_ge (radius y) 2 with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h
  have hl : ∀ᵐ y ∂dx Ω, ∃ z, Tendsto (fun n => f n t y) atTop (𝓝 z) := by
    unfold dx
    rw [← he, ae_restrict_union_iff]
    exact ⟨hnear, houter⟩
  filter_upwards [hl] with y hy
  obtain ⟨z, hz⟩ := hy
  unfold limitFlow
  rwa [hz.limUnder_eq]

/-- Both summands are lower semicontinuous under a.e. convergence on the
slice. Combining their liminfs keeps the original constant. -/
theorem size_limit (hfar : far ⊆ Ω) {f : ℕ → Field} {u : Field}
    (hf : ∀ n, AEStronglyMeasurable (f n) (dx Ω)) (hu : AEStronglyMeasurable u (dx Ω))
    (hl : ∀ᵐ y ∂dx Ω, Tendsto (fun n => f n y) atTop (𝓝 (u y))) :
    sizeX Ω u ≤ liminf (fun n => sizeX Ω (f n)) atTop := by
  have hn : ∀ᵐ y ∂dx (near Ω), Tendsto (fun n => f n y) atTop (𝓝 (u y)) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hl
  have hw : ∀ᵐ y ∂dx far, Tendsto (fun n => weighted (f n) y) atTop (𝓝 (weighted u y)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hfar hl] with y hy
    exact hy.const_smul (wake y)
  have h₁ := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6) (fun n => near_meas (hf n))
    u (near_meas hu) hn
  have h₂ := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ⊤)
    (fun n => weighted_meas (far_meas hfar (hf n))) (weighted u)
    (weighted_meas (far_meas hfar hu)) hw
  rw [size_eq hu (far_meas hfar hu)]
  simp_rw [fun n => size_eq (hf n) (far_meas hfar (hf n))]
  exact (add_le_add h₁ h₂).trans (ENNReal.le_liminf_add _ _)

private theorem controlled_limit (hfar : far ⊆ Ω) {f : ℕ → Flow} (hf : ∀ n, Mem Ω (f n))
    {B : ℕ → ℝ≥0∞} (hB : ∑' n, B n ≠ ⊤)
    (hc : ∀ N n m : ℕ, N ≤ n → N ≤ m → flowSize Ω (f n - f m) < B N) :
    Mem Ω (limitFlow f) ∧ ∀ n, flowSize Ω (f n - limitFlow f) ≤ B n := by
  let u := limitFlow f
  have hu (t : ℝ) : AEStronglyMeasurable (u t) (dx Ω) :=
    measurable_limit (fun n => (hf n).slice t)
  have hb (n : ℕ) : flowSize Ω (f n - u) ≤ B n := by
    refine iSup_le fun t => ?_
    have hl : ∀ᵐ y ∂dx Ω, Tendsto (fun m => (f n t - f m t) y) atTop (𝓝 ((f n t - u t) y)) := by
      filter_upwards [slice_limit hfar hf hB hc t] with y hy
      exact tendsto_const_nhds.sub hy
    refine (size_limit hfar (f := fun m => f n t - f m t)
      (fun m => ((hf n).slice t).sub ((hf m).slice t)) (((hf n).slice t).sub (hu t)) hl).trans ?_
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (le_iSup (fun s => sizeX Ω ((f n - f m) s)) t).trans (hc n n m le_rfl hm).le
  refine ⟨⟨measurable_limit (fun n => (hf n).joint), hu, limit_rest hf, ?_⟩, hb⟩
  have hd : flowSize Ω (u - f 0) ≤ B 0 := by
    rw [← neg_sub (f 0) u]
    simpa only [flowSize, sizeX, Pi.neg_apply, norm_neg] using hb 0
  have hm (t : ℝ) : AEStronglyMeasurable ((u - f 0) t) (dx Ω) :=
    (hu t).sub ((hf 0).slice t)
  have ha := flow_add hm (hf 0).slice (fun t => far_meas hfar (hm t))
    (fun t => far_meas hfar ((hf 0).slice t))
  rw [sub_add_cancel] at ha
  exact ha.trans_lt (ENNReal.add_lt_top.mpr
    ⟨hd.trans_lt (lt_top_iff_ne_top.mpr (ne_top_of_tsum_ne_top hB 0)), (hf 0).finite⟩)

/-- A sequence with geometric control converges in the supremum over *all*
times. There is no exceptional time set in the metric estimate. -/
private theorem complete_of_reps (hfar : far ⊆ Ω) {Y : Type} [MetricSpace Y]
    (r : Y → Flow) (hm : ∀ y, Mem Ω (r y))
    (hd : ∀ x y, flowSize Ω (r x - r y) = ENNReal.ofReal (dist x y))
    (hl : ∀ x : ℕ → Y, Mem Ω (limitFlow (r ∘ x)) →
      ∃ y, ∀ t, r y t =ᵐ[dx Ω] limitFlow (r ∘ x) t) : CompleteSpace Y := by
  let b := fun n : ℕ => ((1 : ℝ) / 2) ^ n
  have hpos : ∀ n, 0 < b n := fun n => pow_pos (by norm_num) n
  have hs : Summable b := summable_geometric_two
  let B := fun n => ENNReal.ofReal (b n)
  have hB : ∑' n, B n ≠ ⊤ := by
    unfold B
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hpos n).le) hs]
    exact ENNReal.ofReal_ne_top
  refine Metric.complete_of_convergent_controlled_sequences b hpos fun x hx => ?_
  have hc (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      flowSize Ω (r (x n) - r (x m)) < B N := by
    rw [hd]
    exact (ENNReal.ofReal_lt_ofReal_iff (hpos N)).mpr (hx N n m hn hm)
  obtain ⟨hu, hb⟩ := controlled_limit hfar (f := r ∘ x) (fun n => hm (x n)) hB hc
  obtain ⟨y, hy⟩ := hl x hu
  refine ⟨y, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hs.tendsto_atTop_zero
  intro n
  apply (ENNReal.ofReal_le_ofReal_iff (hpos n).le).mp
  rw [← hd]
  refine le_trans (le_of_eq (flow_congr hfar ?_)) (hb n)
  intro t
  filter_upwards [hy t] with z hz
  exact congrArg (r (x n) t z - ·) hz

theorem complete (hfar : far ⊆ Ω) : CompleteSpace (X Ω) :=
  complete_of_reps hfar rep rep_mem dist_eq fun _ hu => ⟨mk hfar _ hu, rep_mk hfar _ hu⟩

instance [h : Fact (far ⊆ Ω)] : CompleteSpace (X Ω) := complete h.out

/-! ### Jointly Borel measurable representatives

This subspace keeps the stronger measurability conclusion even at individual
times. A flow specified only on the fluid domain can be extended by zero. -/

namespace Borel

structure Mem (Ω : Set Plane) (v : Flow) : Prop where
  joint : Measurable (Function.uncurry v)
  rest : ∀ t ≤ 0, v t = 0
  finite : flowSize Ω v < ⊤

theorem Mem.slice {v : Flow} (hv : Mem Ω v) (t : ℝ) : Measurable (v t) :=
  hv.joint.comp measurable_prodMk_left

theorem Mem.toMem {v : Flow} (hv : Mem Ω v) : Carrier.Mem Ω v :=
  ⟨hv.joint.aestronglyMeasurable, fun t => (hv.slice t).aestronglyMeasurable,
    hv.rest, hv.finite⟩

theorem Mem.add {u v : Flow} (hu : Mem Ω u) (hv : Mem Ω v) : Mem Ω (u + v) := by
  refine ⟨hu.joint.add hv.joint, ?_, ?_⟩
  · intro t ht
    rw [Pi.add_apply, hu.rest t ht, hv.rest t ht, zero_add]
  · exact (flow_add hu.toMem.slice hv.toMem.slice
      (fun t => (hu.slice t).aestronglyMeasurable)
      (fun t => (hv.slice t).aestronglyMeasurable)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hu.finite, hv.finite⟩)

theorem Mem.smul {u : Flow} (hu : Mem Ω u) (c : ℝ) : Mem Ω (c • u) := by
  refine ⟨hu.joint.const_smul c, ?_, ?_⟩
  · intro t ht
    rw [Pi.smul_apply, hu.rest t ht, smul_zero]
  · rw [flow_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.finite

def space (Ω : Set Plane) : Submodule ℝ (Carrier.X Ω) where
  carrier := {x | ∃ v, Mem Ω v ∧ ∀ t, v t =ᵐ[dx Ω] Carrier.rep x t}
  zero_mem' := ⟨0, ⟨measurable_const, fun _ _ => rfl,
    (flow_zero Ω).trans_lt ENNReal.zero_lt_top⟩, fun t => (Carrier.rep_zero t).symm⟩
  add_mem' := by
    rintro x y ⟨u, hu, hx⟩ ⟨v, hv, hy⟩
    exact ⟨u + v, hu.add hv, fun t => ((hx t).add (hy t)).trans (Carrier.rep_add x y t).symm⟩
  smul_mem' := by
    rintro c x ⟨u, hu, hx⟩
    exact ⟨c • u, hu.smul c, fun t =>
      ((hx t).fun_comp (c • ·)).trans (Carrier.rep_smul c x t).symm⟩

abbrev X (Ω : Set Plane) : Type := ↥(space Ω)

def rep (x : X Ω) : Flow := x.property.choose

theorem rep_mem (x : X Ω) : Mem Ω (rep x) := x.property.choose_spec.1

theorem rep_ae (x : X Ω) (t : ℝ) : rep x t =ᵐ[dx Ω] Carrier.rep x.val t :=
  x.property.choose_spec.2 t

def mk (hfar : far ⊆ Ω) (v : Flow) (hv : Mem Ω v) : X Ω :=
  ⟨Carrier.mk hfar v hv.toMem, v, hv, fun t => (Carrier.rep_mk hfar v hv.toMem t).symm⟩

theorem rep_mk (hfar : far ⊆ Ω) (v : Flow) (hv : Mem Ω v) (t : ℝ) :
    rep (mk hfar v hv) t =ᵐ[dx Ω] v t :=
  (rep_ae _ t).trans (Carrier.rep_mk hfar v hv.toMem t)

theorem rep_add (x y : X Ω) (t : ℝ) :
    rep (x + y) t =ᵐ[dx Ω] rep x t + rep y t :=
  (rep_ae (x + y) t).trans ((Carrier.rep_add x.val y.val t).trans
    ((rep_ae x t).add (rep_ae y t)).symm)

theorem rep_sub (x y : X Ω) (t : ℝ) :
    rep (x - y) t =ᵐ[dx Ω] rep x t - rep y t :=
  (rep_ae (x - y) t).trans ((Carrier.rep_sub x.val y.val t).trans
    ((rep_ae x t).sub (rep_ae y t)).symm)

theorem rep_smul (c : ℝ) (x : X Ω) (t : ℝ) :
    rep (c • x) t =ᵐ[dx Ω] c • rep x t :=
  (rep_ae (c • x) t).trans ((Carrier.rep_smul c x.val t).trans
    ((rep_ae x t).fun_comp (c • ·)).symm)

theorem rep_zero (t : ℝ) : rep (0 : X Ω) t =ᵐ[dx Ω] 0 :=
  (rep_ae _ t).trans (Carrier.rep_zero t)

theorem ext (hfar : far ⊆ Ω) {x y : X Ω} (h : ∀ t, rep x t =ᵐ[dx Ω] rep y t) :
    x = y :=
  Subtype.ext (Carrier.ext hfar fun t => (rep_ae x t).symm.trans ((h t).trans (rep_ae y t)))

theorem norm_eq (hfar : far ⊆ Ω) (x : X Ω) :
    flowSize Ω (rep x) = ENNReal.ofReal ‖x‖ :=
  (flow_congr hfar (rep_ae x)).trans (Carrier.norm_eq x.val)

theorem dist_eq (hfar : far ⊆ Ω) (x y : X Ω) :
    flowSize Ω (rep x - rep y) = ENNReal.ofReal (dist x y) := by
  rw [dist_eq_norm, ← norm_eq hfar]
  exact (flow_congr hfar (rep_sub x y)).symm

theorem complete (hfar : far ⊆ Ω) : CompleteSpace (X Ω) := by
  refine complete_of_reps hfar rep (fun x => (rep_mem x).toMem) (dist_eq hfar) ?_
  intro x hu
  have hm : Measurable (Function.uncurry (limitFlow (rep ∘ x))) :=
    (StronglyMeasurable.limUnder (l := atTop)
      (fun n => (rep_mem (x n)).joint.stronglyMeasurable)).measurable
  have hv : Mem Ω (limitFlow (rep ∘ x)) := ⟨hm, hu.rest, hu.finite⟩
  exact ⟨mk hfar _ hv, rep_mk hfar _ hv⟩

instance [h : Fact (far ⊆ Ω)] : CompleteSpace (X Ω) := complete h.out

theorem mk_rep (hfar : far ⊆ Ω) (x : X Ω) : mk hfar (rep x) (rep_mem x) = x :=
  ext hfar (rep_mk hfar _ _)

theorem mk_eq_mk_iff (hfar : far ⊆ Ω) {u v : Flow} (hu : Mem Ω u) (hv : Mem Ω v) :
    mk hfar u hu = mk hfar v hv ↔ ∀ t, u t =ᵐ[dx Ω] v t := by
  constructor
  · intro h t
    apply (rep_mk hfar u hu t).symm.trans
    rw [h]
    exact rep_mk hfar v hv t
  · intro h
    exact ext hfar fun t => (rep_mk hfar u hu t).trans ((h t).trans (rep_mk hfar v hv t).symm)

theorem norm_mk (hfar : far ⊆ Ω) (v : Flow) (hv : Mem Ω v) :
    flowSize Ω v = ENNReal.ofReal ‖mk hfar v hv‖ :=
  Carrier.norm_mk hfar v hv.toMem

/-- Recover a jointly measurable function on the cylinder. The extension
is zero off the fluid domain and at all nonpositive times. -/
theorem recover (hfar : far ⊆ Ω) (hΩ : MeasurableSet Ω) (v : Flow)
    (hj : Measurable (fun p : ℝ × Ω => v p.1 p.2))
    (hr : ∀ t ≤ 0, v t =ᵐ[dx Ω] 0) (hf : flowSize Ω v < ⊤) :
    ∃ x : X Ω, ∀ t, rep x t =ᵐ[dx Ω] v t := by
  let D : Set (ℝ × Plane) := Ioi 0 ×ˢ Ω
  let w := Function.curry (D.indicator (Function.uncurry v))
  have hj' : Measurable (Function.uncurry w) := by
    apply measurable_of_restrict_of_restrict_compl (show MeasurableSet D from
      measurableSet_Ioi.prod hΩ)
    · let g : D → ℝ × Ω := fun z => (z.val.1, ⟨z.val.2, z.property.2⟩)
      have hg : Measurable g :=
        measurable_subtypeVal.fst.prodMk measurable_subtypeVal.snd.subtype_mk
      have he : D.domRestrict (Function.uncurry w) = (fun p : ℝ × Ω => v p.1 p.2) ∘ g :=
        funext fun z => indicator_of_mem z.property _
      rw [he]
      exact hj.comp hg
    · have he : Dᶜ.domRestrict (Function.uncurry w) = fun _ => (0 : Vec) :=
        funext fun z => indicator_of_notMem z.property _
      rw [he]
      exact measurable_const
  have hw (t : ℝ) (ht : t ≤ 0) : w t = 0 :=
    funext fun y => indicator_of_notMem (show (t, y) ∉ D from fun h => ht.not_gt h.1) _
  have he (t : ℝ) : w t =ᵐ[dx Ω] v t := by
    rcases lt_or_ge 0 t with h | h
    · filter_upwards [ae_restrict_mem hΩ] with y hy
      exact indicator_of_mem (show (t, y) ∈ D from ⟨h, hy⟩) _
    · rw [hw t h]
      exact (hr t h).symm
  have hm : Mem Ω w := ⟨hj', hw, (flow_congr hfar he).trans_lt hf⟩
  exact ⟨mk hfar w hm, fun t => (rep_mk hfar w hm t).trans (he t)⟩

end Borel

end Finn.Carrier
