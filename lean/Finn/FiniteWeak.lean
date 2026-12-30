-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.FiniteCore
public import Finn.DualMildProjected

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteWeak

open Finn.Finite EnergyTest

/-! Weakly continuous representatives on the closed time interval.
The primitive of each spatial probe fixes its pairing at every time.
Weak limits of bounded solenoidal slices realize these pairings. -/

variable {Ω : Set Plane} {k : ℝ} {u b c e : Flow} {G : Stress} {M : ℝ≥0∞}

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

private def value (Ω : Set Plane) (b c e : Flow) (q : Field) (t : ℝ) : ℝ :=
  ∫ s in Ioo 0 t, rates Ω b c e q (grad q) s

private theorem value_continuous (H : Slices Ω k u b c e G) {q : Field}
    (hq : DualMild.Probe Ω q) : ContinuousOn (value Ω b c e q) (Icc 0 k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hi {a : Flow} {v : Field} (ha : MemLp (Function.uncurry a) 2 (cylinder Ω k))
      (hv : MemLp v 2 (dx Ω)) :
      Integrable (fun s => pairing Ω (a s) v) (volume.restrict (Ioo 0 k)) :=
    (inner_integrable ha (hv.comp_snd _)).integral_prod_left
  have hiq : IntegrableOn (rates Ω b c e q (grad q)) (Icc 0 k) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact ((hi H.body (DualMild.smooth_mem hq.1)).add
      (hi H.left (DualMild.smooth_mem (Tested.smooth_Dx hq.1 0)))).add
      (hi H.right (DualMild.smooth_mem (Tested.smooth_Dx hq.1 1)))
  refine (intervalIntegral.continuousOn_primitive hiq).congr fun t _ => ?_
  rw [value, restrict_Ioo_eq_restrict_Ioc]

private structure AtTime (Ω : Set Plane) (b c e : Flow) (M : ℝ≥0∞) (t : ℝ) (f : Field) :
    Prop where
  datum : Datum Ω f
  bound : eLpNorm f 2 (dx Ω) ≤ M
  test : ∀ q, DualMild.Probe Ω q → pairing Ω f q = value Ω b c e q t

/-- The probe identities survive passage to a weak subsequential limit.
This applies both to sequences of good times and to the completed flow. -/
private theorem limit_at (H : Slices Ω k u b c e G) (hM : M < ⊤)
    {r : ℕ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 k) (hr : Tendsto r atTop (𝓝[Icc 0 k] t))
    {f : ℕ → Field} (hf : ∀ n, AtTime Ω b c e M (r n) (f n)) :
    ∃ (σ : ℕ → ℕ) (z : Field), AtTime Ω b c e M t z ∧
      ∀ g : Field, MemLp g 2 (dx Ω) →
        Tendsto (fun j => pairing Ω (f (σ j)) g) atTop (𝓝 (pairing Ω z g)) := by
  obtain ⟨σ, hσ, z, hz, hb, hl⟩ :=
    weak_subseq hM (fun n => (hf n).datum) (fun n => (hf n).bound)
  refine ⟨σ, z, ⟨hz, hb, ?_⟩, hl⟩
  intro q hq
  have hv := (value_continuous H hq t ht).tendsto.comp (hr.comp hσ.tendsto_atTop)
  exact tendsto_nhds_unique (hl q (DualMild.smooth_mem hq.1))
    (hv.congr fun j => ((hf (σ j)).test q hq).symm)

private theorem good_times (hk : 0 < k) {S : Set ℝ}
    (hS : ∀ᵐ t ∂volume.restrict (Ioo 0 k), t ∈ S) : Icc 0 k ⊆ closure (Ioo 0 k ∩ S) := by
  rw [← closure_Ioo hk.ne]
  refine closure_minimal (fun t ht => mem_closure_iff.mpr ?_) isClosed_closure
  intro U hU htu
  have hd := Measure.dense_of_ae (ae_imp_of_ae_restrict hS)
  obtain ⟨s, ⟨hs, hi⟩, hp⟩ :=
    hd.inter_open_nonempty (U ∩ Ioo 0 k) (hU.inter isOpen_Ioo) ⟨t, htu, ht⟩
  exact ⟨s, hs, hi, hp hi⟩

/-- Keep the original fields at good interior times. This gives equality
of whole time slices almost everywhere, even before taking spatial classes. -/
private theorem complete (hk : 0 < k) (H : Slices Ω k u b c e G) (hM : M < ⊤)
    (ha : ∀ᵐ t ∂volume.restrict (Ioo 0 k), AtTime Ω b c e M t (u t)) :
    ∃ w : Flow, w 0 = 0 ∧ (∀ t ∈ Icc 0 k, AtTime Ω b c e M t (w t)) ∧
      u =ᵐ[volume.restrict (Ioo 0 k)] w := by
  let S := {t | AtTime Ω b c e M t (u t)}
  have hx (t : ℝ) (ht : t ∈ Icc 0 k) :
      ∃ z : Field, AtTime Ω b c e M t z ∧ (t = 0 → z = 0) ∧ (t ∈ Ioo 0 k ∩ S → u t = z) := by
    by_cases h0 : t = 0
    · subst t
      refine ⟨0, ⟨⟨MemLp.zero, ?_⟩, ?_, ?_⟩, fun _ => rfl, ?_⟩
      · intro φ _
        simp
      · simp
      · intro q _
        simp [pairing, value]
      · exact fun h => (lt_irrefl _ h.1.1).elim
    by_cases hs : t ∈ Ioo 0 k ∩ S
    · exact ⟨u t, hs.2, fun h => (h0 h).elim, fun _ => rfl⟩
    obtain ⟨r, hr, hl⟩ := mem_closure_iff_seq_limit.mp (good_times hk (S := S) ha ht)
    have hrl : Tendsto r atTop (𝓝[Icc 0 k] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun n => Ioo_subset_Icc_self (hr n).1⟩
    obtain ⟨_, z, hz, _⟩ :=
      limit_at H hM ht hrl (f := u ∘ r) (fun n => (hr n).2)
    exact ⟨z, hz, fun h => (h0 h).elim, fun h => (hs h).elim⟩
  choose! w hw h0 he using hx
  refine ⟨w, h0 0 (left_mem_Icc.mpr hk.le) rfl, hw, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ha] with t ht ht'
  exact he t (Ioo_subset_Icc_self ht) ⟨ht, ht'⟩

private theorem weak_continuous (hd : DualMild.Density Ω) (H : Slices Ω k u b c e G)
    (hM : M < ⊤) {w : Flow} (hw : ∀ t ∈ Icc 0 k, AtTime Ω b c e M t (w t))
    (g : Field) (hg : MemLp g 2 (dx Ω)) :
    ContinuousOn (fun t => pairing Ω (w t) g) (Icc 0 k) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro t
  refine tendsto_of_subseq_tendsto fun r hr => ?_
  have hrl : Tendsto (fun n => (r n : ℝ)) atTop (𝓝[Icc 0 k] (t : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_subtypeVal.tendsto t).comp hr,
      Eventually.of_forall fun n => (r n).property⟩
  obtain ⟨σ, z, hz, hl⟩ := limit_at H hM t.property hrl (f := fun n => w (r n))
    (fun n => hw _ (r n).property)
  have ht := hw _ t.property
  have he := DualMild.eq_of_probes hd hz.datum ht.datum fun q hq =>
    (hz.test q hq).trans (ht.test q hq).symm
  have hp : pairing Ω z g = pairing Ω (w t) g := DualMild.pairing_congr he EventuallyEq.rfl
  have h := hl g hg
  rw [hp] at h
  exact ⟨σ, h⟩

-- Keep the solver's named argument ho. Density suffices on any domain.
set_option linter.unusedVariables false in
/-- A bounded family of variational slices with common test identities
has an admissible representative on the closed interval, starting at zero. -/
theorem rep (ho : IsOpen Ω) (hk : 0 < k) (hd : DualMild.Density Ω)
    (H : Slices Ω k u b c e G) (hc : Common Ω k u b c e) (hb : Bounded Ω k u) :
    ∃ w : Flow, w 0 = 0 ∧ Admissible Ω k w G ∧
      ∀ᵐ s ∂volume.restrict (Ioo 0 k), w s =ᵐ[dx Ω] u s := by
  obtain ⟨M, hM, hu⟩ := hb
  have ha : ∀ᵐ t ∂volume.restrict (Ioo 0 k), AtTime Ω b c e M t (u t) := by
    filter_upwards [H.trace, hc, hu] with t ht he hm
    refine ⟨⟨ht.1.1, ht.2⟩, hm, ?_⟩
    intro q hq
    have hD : MemLp (grad q) 2 (dx Ω) :=
      memLp_pi_iff.mpr fun i => DualMild.smooth_mem (Tested.smooth_Dx hq.1 i)
    exact he q (grad q)
      (smooth_zeroTrace hq.1.1 hq.1.2.2 (DualMild.smooth_mem hq.1) hD)
      (smooth_solenoidal hq.1.1 hq.1.2.2 hq.2)
  obtain ⟨w, h0, hw, he⟩ := complete hk H hM ha
  refine ⟨w, h0, ⟨?_, ?_, H.grad, ?_, fun t ht => (hw t ht).datum.2,
    weak_continuous hd H hM hw⟩, ?_⟩
  · have : SFinite (dx Ω) := by unfold dx; infer_instance
    refine H.vel.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
    exact congrFun hp p.2
  · exact (iSup₂_le fun t ht => (hw t ht).bound).trans_lt hM
  · filter_upwards [H.trace, he] with t ht heq
    rw [← heq]
    exact ht.1
  · filter_upwards [he] with t heq
    rw [heq]

end Finn.FiniteWeak
