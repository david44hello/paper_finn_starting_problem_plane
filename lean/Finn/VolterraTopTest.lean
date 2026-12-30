-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraTopSolve

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraTop
open Window

/-! Testing in the lag variable. We first use the continuous Lᵠ pairing,
then pass to L¹ tests without a measurability assumption in L∞. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q t : ℝ} {f g w : Field} {d : Speed} {V G : Flow}

private theorem reflect (ht : 0 < t) {F : ℝ → ℝ} (hi : IntegrableOn F (Ioo 0 t)) :
    IntegrableOn (fun u => F (t-u)) (Ioo 0 t) ∧
      (∫ u in Ioo 0 t, F (t-u)) = ∫ r in Ioo 0 t, F r := by
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hi ⊢
    simpa only [sub_zero, sub_self] using (hi.comp_sub_left t).symm
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_sub_left F, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]

namespace Inputs

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)
  {v : ℝ → X (exterior K a) q}

/-- Representatives may be chosen independently at each positive time. -/
theorem test_lag (hf : Good (exterior K a) q f) (hv : D.Solves d f v)
    (he : ∀ r : ℝ, 0 < r → ⇑(v r) =ᵐ[dx (exterior K a)] V r)
    (ht : 0 < t) (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    let Ω := exterior K a
    let F := fun u => d (t-u) * pairing Ω (T.divergence a 0 t (t-u) (column (V (t-u)))) g
    IntegrableOn F (Ioo 0 t) ∧
      pairing Ω (V t) g = pairing Ω (T.forward a 0 t 0 f) g + ∫ u in Ioo 0 t, F u := by
  have hq : 1 < q := lt_trans one_lt_two D.high
  let L := observe hq hg
  let F := fun r => d r * pairing (exterior K a) (T.divergence a 0 t r (column (V r))) g
  have h : (fun r => L (D.kernel d t r (v r))) =ᵐ[volume.restrict (Ioo 0 t)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [kernel_apply, map_smul, smul_eq_mul]
    exact congrArg (d r * ·) (observe_ae hq hg (D.op_ae hr.2 (he r hr.1)))
  have hi := hv.integrable t ht
  have hi' : IntegrableOn F (Ioo 0 t) := (L.integrable_comp hi).congr h
  obtain ⟨hr, hr'⟩ := reflect ht hi'
  refine ⟨hr, ?_⟩
  have hsol := congrArg L (hv.eqn t ht)
  rw [map_add, ← L.integral_comp_comm hi, integral_congr_ae h, ← hr'] at hsol
  rw [← observe_ae hq hg (he t ht), ← observe_ae hq hg (D.laws.free_ae D.high D.scale hf ht)]
  exact hsol

/-- The divergence constraint and zero normal trace survive the Bochner
integral because they are tested by gradients of compactly supported functions. -/
theorem good (hf : Good (exterior K a) q f) (hv : D.Solves d f v)
    (he : ∀ r : ℝ, 0 < r → ⇑(v r) =ᵐ[dx (exterior K a)] V r)
    (ht : 0 < t) : Good (exterior K a) q (V t) := by
  have hm (r : ℝ) (hr : 0 < r) := (Lp.memLp (v r)).ae_eq (he r hr)
  refine ⟨hm t ht, ?_⟩
  intro φ hφ
  let z : Field := fun y => WithLp.toLp 2 (fun i => Dx i φ y)
  have hz : MemLp z (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) := by
    apply memLp_piLp_iff.mpr
    intro i
    have h : Continuous (Dx i φ) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (h.memLp_of_hasCompactSupport (μ := volume) (hφ.2.1.fderiv_apply ℝ (axis i))).restrict _
  have hp (u : Field) : pairing (exterior K a) u z =
      ∫ y, ∑ i, u y i * Dx i φ y ∂dx (exterior K a) := by
    simp [pairing, z, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have h0 : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have hs : Solenoidal (exterior K a) (T.forward a 0 t 0 f) :=
    (D.laws.composition.1 false q (one_lt_two.trans D.high) a D.scale 0 h0 0 t ht f hf).2.1
  rw [← hp, (D.test_lag hf hv he ht hz).2, hp, hs φ hφ, zero_add]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hdiv : Solenoidal (exterior K a) (T.divergence a 0 t (t-u) (column (V (t-u)))) :=
    (D.laws.composition.2 q D.high.le a D.scale 0 h0 (t-u) t (sub_lt_self _ hu.1) _
      (column_size _ _ _ (hm _ (sub_pos.mpr hu.2))).1).2.1
  rw [hp, hdiv φ hφ, mul_zero, Pi.zero_apply]

end Inputs

/-- Approximation simultaneously in the test space and against any given
integrable pairing. There is no a priori L∞ condition on the solution. -/
private theorem approximate (hg : MemLp g 1 (dx Ω)) (p : ℝ≥0∞) :
    ∃ z : ℕ → Field, (∀ n, MemLp (z n) p (dx Ω)) ∧
      (∀ n, MemLp (z n) 1 (dx Ω) ∧ eLpNorm (z n) 1 (dx Ω) ≤ eLpNorm g 1 (dx Ω)) ∧
      ∀ f : Field, Integrable (fun y => inner ℝ (f y) (g y)) (dx Ω) →
        Tendsto (fun n => pairing Ω f (z n)) atTop (𝓝 (pairing Ω f g)) := by
  let : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have hm := hg.aestronglyMeasurable
  let S (n : ℕ) := spanningSets (dx Ω) n ∩ {y | ‖hm.mk g y‖ ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_spanningSets _ n).inter
      (measurableSet_le hm.stronglyMeasurable_mk.measurable.norm measurable_const)
  have hmon : Monotone S := by
    intro i j hij y hy
    exact ⟨monotone_spanningSets _ hij hy.1, le_trans (show ‖hm.mk g y‖ ≤ (i : ℝ) from hy.2)
      (Nat.cast_le.mpr hij)⟩
  have hun : ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
    exact ((eventually_mem_spanningSets (dx Ω) y).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖hm.mk g y‖))).exists
  refine ⟨fun n => (S n).indicator g, ?_,
    fun n => ⟨hg.indicator (hs n).nullMeasurableSet,
      eLpNorm_indicator_le _ (hs n).nullMeasurableSet⟩, ?_⟩
  · intro n
    rw [memLp_indicator_iff_restrict (hs n).nullMeasurableSet]
    have : IsFiniteMeasure ((dx Ω).restrict (S n)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_left).trans_lt
        (measure_spanningSets_lt_top (dx Ω) n)).ne
    apply MemLp.of_bound hm.restrict (n : ℝ)
    filter_upwards [ae_restrict_mem (hs n), ae_restrict_of_ae hm.ae_eq_mk] with y hy h
    rw [h]
    exact hy.2
  · intro f hi
    have h := tendsto_setIntegral_of_monotone (s := S) (hs) hmon hi.integrableOn
    rw [hun, setIntegral_univ] at h
    apply h.congr
    intro n
    rw [← integral_indicator (hs n)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ S n <;> simp [hy]

private theorem inner_top (hw : MemLp w ⊤ (dx Ω)) (hg : MemLp g 1 (dx Ω)) :
    Integrable (fun y => inner ℝ (w y) (g y)) (dx Ω) :=
  memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hw hg)

theorem test_one {p : ℝ≥0∞} {B : ℝ → ℝ≥0∞}
    (hfin : ∀ g : Field, MemLp g p (dx Ω) →
      IntegrableOn (fun u => d u * pairing Ω (G u) g) (Ioo 0 t) ∧
      pairing Ω f g = pairing Ω w g + ∫ u in Ioo 0 t, d u * pairing Ω (G u) g)
    (hd : ∀ u, ‖d u‖ ≤ 1) (hw : MemLp w ⊤ (dx Ω))
    (hG : ∀ u ∈ Ioo 0 t, eLpNorm (G u) ⊤ (dx Ω) ≤ B u)
    (hm : Measurable B) (hb : (∫⁻ u in Ioo 0 t, B u) < ⊤) :
    Window.Tested Ω 1 t f w d G := by
  intro g hg hi
  obtain ⟨z, hz, hz', hlim⟩ := approximate hg p
  let ν := volume.restrict (Ioo 0 t)
  let F (x : Field) (u : ℝ) := d u * pairing Ω (G u) x
  let N := eLpNorm g 1 (dx Ω)
  have hn : N < ⊤ := hg.eLpNorm_lt_top
  have hB : ∀ᵐ u ∂ν, B u < ⊤ := ae_lt_top' hm.aemeasurable hb.ne
  have hconv : ∀ᵐ u ∂ν, Tendsto (fun n => F (z n) u) atTop (𝓝 (F g u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hB] with u hu hbu
    have hu' : MemLp (G u) ⊤ (dx Ω) := (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr
      ((hG u hu).trans_lt hbu)
    exact tendsto_const_nhds.mul (hlim _ (inner_top hu' hg))
  have hmeas (n : ℕ) : AEStronglyMeasurable (F (z n)) ν := (hfin _ (hz n)).1.1
  have hbound : Integrable (fun u => (B u * N).toReal) ν := by
    apply integrable_toReal_of_lintegral_ne_top (f := fun u => B u * N)
      (hm.mul measurable_const).aemeasurable
    rw [lintegral_mul_const' _ _ hn.ne]
    exact (ENNReal.mul_lt_top hb hn).ne
  have hdom (n : ℕ) : ∀ᵐ u ∂ν, ‖F (z n) u‖ ≤ (B u * N).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hB] with u hu hbu
    unfold F
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hd u)).trans ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (ENNReal.mul_lt_top hbu hn).ne
      ((pairing_top_le (hz' n).1).trans (mul_le_mul' (hG u hu) (hz' n).2))
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hconv,
    hasFiniteIntegral_of_dominated_convergence hbound.2 hdom hconv⟩, ?_⟩
  have htime := tendsto_integral_of_dominated_convergence _ hmeas hbound hdom hconv
  exact tendsto_nhds_unique (hlim f hi)
    (((hlim w (inner_top hw hg)).add htime).congr fun n => (hfin _ (hz n)).2.symm)

end Finn.VolterraTop
