-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildProjected
public import Finn.PlaneBase

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.TraceRep

/-! Weak time traces for essentially bounded solenoidal flows. Each probe
can have its own exceptional set. Separability gives a single full-measure
set of times on which a determining family of pairings is known. -/

variable {Ω : Set Plane} {k : ℝ} {u : Flow} {f : Field} {M : ℝ≥0∞}

private theorem pairing_toLp {v q : Field} (hv : MemLp v 2 (dx Ω)) (hq : MemLp q 2 (dx Ω)) :
    pairing Ω v q = inner ℝ (hv.toLp v) (hq.toLp q) := by
  rw [L2.inner_def]
  exact DualMild.pairing_congr hv.coeFn_toLp.symm hq.coeFn_toLp.symm

/-- Choose actual smooth fields representing a countable dense subset
of the probe classes. Equality on them extends to every probe by continuity
in the second argument, and density then identifies the solenoidal data. -/
private theorem separating (hd : DualMild.Density Ω) :
    ∃ Q : Set Field, Q.Countable ∧ (∀ q ∈ Q, DualMild.Probe Ω q) ∧
      ∀ v w : Field, Datum Ω v → Datum Ω w →
        (∀ q ∈ Q, pairing Ω v q = pairing Ω w q) → v =ᵐ[dx Ω] w := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  let P : Set (Lp Vec 2 (dx Ω)) :=
    {x | ∃ (q : Field) (hq : DualMild.Probe Ω q), (DualMild.smooth_mem hq.1).toLp q = x}
  obtain ⟨S, hS, hsub, hcl⟩ := TopologicalSpace.exists_countable_dense_subset P
  have hrep (i : S) :
      ∃ (q : Field) (hq : DualMild.Probe Ω q), (DualMild.smooth_mem hq.1).toLp q = i.val :=
    hsub i.property
  choose q hq he using hrep
  let : Countable S := hS.to_subtype
  refine ⟨range q, countable_range q, forall_mem_range.mpr hq, ?_⟩
  intro v w hv hw h
  have ha : EqOn (fun x => inner ℝ (hv.1.toLp v) x) (fun x => inner ℝ (hw.1.toLp w) x) S := by
    intro x hx
    let i : S := ⟨x, hx⟩
    have hi := h (q i) (mem_range_self i)
    rw [pairing_toLp hv.1 (DualMild.smooth_mem (hq i).1),
        pairing_toLp hw.1 (DualMild.smooth_mem (hq i).1), he i] at hi
    exact hi
  apply DualMild.eq_of_probes hd hv hw
  intro g hg
  have hm := DualMild.smooth_mem hg.1
  rw [pairing_toLp hv.1 hm, pairing_toLp hw.1 hm]
  exact ha.closure (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    (hcl (show hm.toLp g ∈ P from ⟨g, hg, rfl⟩))

/-- Sequential weak compactness on the fluid domain, keeping the bound
and the zero normal trace of the limiting velocity. -/
private theorem weak_subseq {f : ℕ → Field} (hM : M < ⊤)
    (hf : ∀ n, Datum Ω (f n)) (hb : ∀ n, eLpNorm (f n) 2 (dx Ω) ≤ M) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ z : Field, Datum Ω z ∧ eLpNorm z 2 (dx Ω) ≤ M ∧
      ∀ g : Field, MemLp g 2 (dx Ω) →
        Tendsto (fun j => pairing Ω (f (s j)) g) atTop (𝓝 (pairing Ω z g)) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let X := Lp Vec 2 (dx Ω)
  let v : ℕ → X := fun n => (hf n).1.toLp (f n)
  let w : ℕ → WeakDual ℝ X := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ X (v n))
  have hw (n : ℕ) : w n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ X) M.toReal := by
    change InnerProductSpace.toDual ℝ X (v n) ∈ Metric.closedBall (0 : StrongDual ℝ X) _
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    unfold v
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hM.ne (hb n)
  obtain ⟨l, hl, s, hs, hwlim⟩ := WeakDual.isSeqCompact_closedBall ℝ X 0 M.toReal hw
  let z : X := (InnerProductSpace.toDual ℝ X).symm (WeakDual.toStrongDual l)
  have hz : eLpNorm (⇑z) 2 (dx Ω) ≤ M := by
    apply (ENNReal.toReal_le_toReal (Lp.memLp z).eLpNorm_ne_top hM.ne).mp
    rw [← Lp.norm_def]
    unfold z
    rw [LinearIsometryEquiv.norm_map]
    simpa only [mem_preimage, mem_closedBall_zero_iff] using hl
  have hlim (g : Field) (hg : MemLp g 2 (dx Ω)) :
      Tendsto (fun j => pairing Ω (f (s j)) g) atTop (𝓝 (pairing Ω z g)) := by
    have hp (x : X) : pairing Ω x g = inner ℝ x (hg.toLp g) := by
      rw [L2.inner_def]
      exact DualMild.pairing_congr EventuallyEq.rfl hg.coeFn_toLp.symm
    have h : Tendsto (fun j => inner ℝ (v (s j)) (hg.toLp g)) atTop
        (𝓝 (inner ℝ z (hg.toLp g))) := by
      unfold z
      rw [InnerProductSpace.toDual_symm_apply]
      exact WeakDual.tendsto_iff_forall_eval_tendsto.mp hwlim _
    rw [hp]
    exact h.congr fun j => (hp _).symm.trans
      (DualMild.pairing_congr (hf (s j)).1.coeFn_toLp EventuallyEq.rfl)
  refine ⟨s, hs, z, ⟨Lp.memLp z, ?_⟩, hz, hlim⟩
  intro φ hφ
  have hg := PlaneBase.test_gradient hφ
  have hm : MemLp (PlaneBase.gradient φ) 2 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict Ω
  have h := hlim _ hm
  simp only [pairing, PlaneBase.dot_gradient, fun n => (hf n).2 φ hφ] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Continuous scalar traces on a separating family of probes. -/
private structure Traces (Ω : Set Plane) (k : ℝ) where
  Q : Set Field
  value : Field → ℝ → ℝ
  probe : ∀ q ∈ Q, DualMild.Probe Ω q
  continuous : ∀ q ∈ Q, ContinuousOn (value q) (Icc 0 k)
  separates : ∀ v w : Field, Datum Ω v → Datum Ω w →
    (∀ q ∈ Q, pairing Ω v q = pairing Ω w q) → v =ᵐ[dx Ω] w

private structure AtTime (T : Traces Ω k) (M : ℝ≥0∞) (t : ℝ) (v : Field) : Prop where
  datum : Datum Ω v
  bound : eLpNorm v 2 (dx Ω) ≤ M
  test : ∀ q ∈ T.Q, pairing Ω v q = T.value q t

/-- The probe identities survive passage to a weak subsequential limit.
This applies both to sequences of good times and to the completed flow. -/
private theorem limit_at (T : Traces Ω k) (hM : M < ⊤)
    {r : ℕ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 k) (hr : Tendsto r atTop (𝓝[Icc 0 k] t))
    {v : ℕ → Field} (hv : ∀ n, AtTime T M (r n) (v n)) :
    ∃ (σ : ℕ → ℕ) (z : Field), AtTime T M t z ∧
      ∀ g : Field, MemLp g 2 (dx Ω) →
        Tendsto (fun j => pairing Ω (v (σ j)) g) atTop (𝓝 (pairing Ω z g)) := by
  obtain ⟨σ, hσ, z, hz, hb, hl⟩ :=
    weak_subseq hM (fun n => (hv n).datum) (fun n => (hv n).bound)
  refine ⟨σ, z, ⟨hz, hb, ?_⟩, hl⟩
  intro q hq
  have hc := (T.continuous q hq t ht).tendsto.comp (hr.comp hσ.tendsto_atTop)
  exact tendsto_nhds_unique (hl q (DualMild.smooth_mem (T.probe q hq).1))
    (hc.congr fun j => ((hv (σ j)).test q hq).symm)

private theorem good_times (hk : 0 < k) {S : Set ℝ}
    (hS : ∀ᵐ t ∂volume.restrict (Ioo 0 k), t ∈ S) : Icc 0 k ⊆ closure (Ioo 0 k ∩ S) := by
  rw [← closure_Ioo hk.ne]
  refine closure_minimal (fun t ht => mem_closure_iff.mpr ?_) isClosed_closure
  intro U hU htu
  have hd := Measure.dense_of_ae (ae_imp_of_ae_restrict hS)
  obtain ⟨s, ⟨hs, hi⟩, hp⟩ :=
    hd.inter_open_nonempty (U ∩ Ioo 0 k) (hU.inter isOpen_Ioo) ⟨t, htu, ht⟩
  exact ⟨s, hs, hi, hp hi⟩

/-- Retain the original fields at good interior times. At zero the weak
limit agrees spatially almost everywhere with the prescribed datum, so
using that datum literally also preserves the original norm bound. -/
private theorem complete (hk : 0 < k) (T : Traces Ω k) (hM : M < ⊤) (hf : Datum Ω f)
    (hinit : ∀ q ∈ T.Q, pairing Ω f q = T.value q 0)
    (ha : ∀ᵐ t ∂volume.restrict (Ioo 0 k), AtTime T M t (u t)) :
    ∃ w : Flow, w 0 = f ∧ (∀ t ∈ Icc 0 k, AtTime T M t (w t)) ∧
      w =ᵐ[volume.restrict (Ioo 0 k)] u := by
  let S := {t | AtTime T M t (u t)}
  have hx (t : ℝ) (ht : t ∈ Icc 0 k) :
      ∃ z : Field, AtTime T M t z ∧ (t = 0 → z = f) ∧ (t ∈ Ioo 0 k ∩ S → z = u t) := by
    by_cases hs : t ∈ Ioo 0 k ∩ S
    · exact ⟨u t, hs.2, fun h => (hs.1.1.ne h.symm).elim, fun _ => rfl⟩
    obtain ⟨r, hr, hl⟩ := mem_closure_iff_seq_limit.mp (good_times hk (S := S) ha ht)
    have hrl : Tendsto r atTop (𝓝[Icc 0 k] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun n => Ioo_subset_Icc_self (hr n).1⟩
    obtain ⟨_, z, hz, _⟩ := limit_at T hM ht hrl (v := u ∘ r) (fun n => (hr n).2)
    by_cases h0 : t = 0
    · subst t
      have he := T.separates f z hf hz.datum fun q hq =>
        (hinit q hq).trans (hz.test q hq).symm
      exact ⟨f, ⟨hf, (eLpNorm_congr_ae he).trans_le hz.bound, hinit⟩,
        fun _ => rfl, fun h => (hs h).elim⟩
    exact ⟨z, hz, fun h => (h0 h).elim, fun h => (hs h).elim⟩
  choose! w hw h0 he using hx
  refine ⟨w, h0 0 (left_mem_Icc.mpr hk.le) rfl, hw, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ha] with t ht ht'
  exact he t (Ioo_subset_Icc_self ht) ⟨ht, ht'⟩

private theorem weak_continuous (T : Traces Ω k) (hM : M < ⊤)
    {w : Flow} (hw : ∀ t ∈ Icc 0 k, AtTime T M t (w t))
    (g : Field) (hg : MemLp g 2 (dx Ω)) :
    ContinuousOn (fun t => pairing Ω (w t) g) (Icc 0 k) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro t
  refine tendsto_of_subseq_tendsto fun r hr => ?_
  have hrl : Tendsto (fun n => (r n : ℝ)) atTop (𝓝[Icc 0 k] (t : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_subtypeVal.tendsto t).comp hr,
      Eventually.of_forall fun n => (r n).property⟩
  obtain ⟨σ, z, hz, hl⟩ := limit_at T hM t.property hrl (v := fun n => w (r n))
    (fun n => hw _ (r n).property)
  have ht := hw _ t.property
  have he := T.separates z (w t) hz.datum ht.datum fun q hq =>
    (hz.test q hq).trans (ht.test q hq).symm
  have hp : pairing Ω z g = pairing Ω (w t) g := DualMild.pairing_congr he EventuallyEq.rfl
  have h := hl g hg
  rw [hp] at h
  exact ⟨σ, h⟩

-- Openness is retained in the interface. Density suffices on any domain.
set_option linter.unusedVariables false in
/-- Continuous scalar traces for smooth solenoidal probes determine a
weakly continuous representative with the prescribed initial field. -/
theorem representative (ho : IsOpen Ω) (hk : 0 < k) (hd : DualMild.Density Ω)
    (hf : Datum Ω f)
    (hu : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 k),
      Solenoidal Ω (u t) ∧ eLpNorm (u t) 2 (dx Ω) ≤ M)
    (htest : ∀ q : Field, DualMild.Probe Ω q → ∃ l : ℝ → ℝ,
      ContinuousOn l (Icc 0 k) ∧ l 0 = pairing Ω f q ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 k), pairing Ω (u t) q = l t) :
    ∃ w : Flow, w 0 = f ∧ (∀ᵐ t ∂volume.restrict (Ioo 0 k), w t = u t) ∧
      (∀ t ∈ Icc 0 k, Solenoidal Ω (w t)) ∧
      (⨆ t ∈ Icc (0:ℝ) k, eLpNorm (w t) 2 (dx Ω)) < ⊤ ∧
      ∀ v : Field, MemLp v 2 (dx Ω) → ContinuousOn (fun t => pairing Ω (w t) v) (Icc 0 k) := by
  obtain ⟨M, hM, hb⟩ := hu
  obtain ⟨Q, hQ, hp, hsep⟩ := separating hd
  choose! l hc hzero he using htest
  let T : Traces Ω k := ⟨Q, l, hp, fun q hq => hc q (hp q hq), hsep⟩
  have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 k), ∀ q ∈ Q, pairing Ω (u t) q = l q t :=
    (ae_ball_iff hQ).mpr fun q hq => he q (hp q hq)
  have ha : ∀ᵐ t ∂volume.restrict (Ioo 0 k), AtTime T M t (u t) := by
    filter_upwards [hb, hall] with t ht hq
    have hm : MemLp (u t) 2 (dx Ω) :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (ht.2.trans_lt hM)
    exact ⟨⟨hm, ht.1⟩, ht.2, hq⟩
  obtain ⟨w, hw0, hw, hw'⟩ :=
    complete hk T hM hf (fun q hq => (hzero q (hp q hq)).symm) ha
  exact ⟨w, hw0, hw', fun t ht => (hw t ht).datum.2,
    (iSup₂_le fun t ht => (hw t ht).bound).trans_lt hM, weak_continuous T hM hw⟩

end Finn.TraceRep
