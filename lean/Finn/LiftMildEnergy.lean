-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildTesting

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

open EnergyTest

/-! A qualitative alternative to ProjectedEnergy. Observation times in
this input are lags from the initial time. The bound is only at the
initial time. The equation and both energy estimates will be derived. -/

variable {K Ω : Set Plane} {T : Evolution} {Q : Window.Projection} {a r k : ℝ}
  {e : Field} {h : Speed} {V : ℝ → Flow} {G : ℝ → Stress}

def ProjectedRegular (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Continuous h → MeasurableSpeed h → ∀ e,
    MemLp e 2 (dx (exterior K a)) →
    ∃ (V : ℝ → Flow) (G : ℝ → Stress),
      Measurable (Function.uncurry (row V)) ∧
      (∀ i, Measurable (Function.uncurry (row (column G i)))) ∧
      ∀ r, (∀ k > 0, Admissible (exterior K a) k (V r) (G r)) ∧
        eLpNorm (V r 0) 2 (dx (exterior K a)) ≤ eLpNorm e 2 (dx (exterior K a)) ∧
        ∀ x > 0, V r x =ᵐ[dx (exterior K a)] T.projected a h (x+r) r e

def delay {X : Type} [Zero X] (V : ℝ → ℝ → X) (r t : ℝ) : X :=
  if r < t then V r (t-r) else 0

private theorem delay_meas (hv : Measurable (Function.uncurry (row V))) :
    Measurable (Function.uncurry (row (delay V))) := by
  have he : Function.uncurry (row (delay V)) = fun p : ℝ × ℝ × Plane =>
      if p.1 < p.2.1 then V p.1 (p.2.1-p.1) p.2.2 else 0 := by
    funext p
    simp only [Function.uncurry, row, delay]
    split <;> rfl
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd.fst)
    (hv.comp (measurable_fst.prodMk
      ((measurable_snd.fst.sub measurable_fst).prodMk measurable_snd.snd))) measurable_const

private theorem delay_col (G : ℝ → Stress) (i : Fin 2) :
    column (delay G) i = delay (column G i) := by
  funext r t y
  simp only [column,delay]
  split <;> rfl

private theorem trace_delay (ha : ∀ k > 0, Admissible Ω k (V r) (G r)) :
    ∀ᵐ t, ZeroTrace Ω (delay V r t) (delay G r t) := by
  have hw : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∈ Ioo (0:ℝ) (n+1) →
      ZeroTrace Ω (V r x) (G r x) :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Ioo).mp
      (ha (n+1) (by positivity)).trace
  filter_upwards [(measurePreserving_add_right volume (-r)).quasiMeasurePreserving.ae hw] with t ht
  by_cases hx : r < t
  · rw [delay,delay,ite_eq_left hx,ite_eq_left hx]
    obtain ⟨n,hn⟩ := exists_nat_gt (t-r)
    exact ht n ⟨sub_pos.mpr hx,hn.trans (lt_add_one _)⟩
  · rw [delay,delay,ite_eq_right hx,ite_eq_right hx]
    exact ⟨MemLp.zero,MemLp.zero,fun _ => 0,fun _ => ⟨contDiff_const,
      HasCompactSupport.zero,by simp⟩,by simp,by simp [show grad 0 = 0 by ext; simp [grad,Dx]]⟩

private theorem weak_delay (ha : ∀ k > 0, Admissible Ω k (V r) (G r))
    (g : Field) (hg : MemLp g 2 (dx Ω)) :
    ContinuousOn (fun t => pairing Ω (delay V r t) g) (Ioi r) := by
  intro t ht
  have hx := sub_pos.mpr (show r < t from ht)
  have hy := ((ha (t-r+1) (by positivity)).weak g hg).continuousAt
    (Icc_mem_nhds hx (lt_add_one (t-r)))
  refine ContinuousAt.continuousWithinAt ?_
  apply (hy.comp (f := fun x : ℝ => x-r) (x := t) (continuousAt_id.sub continuousAt_const)).congr
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx'
  simp only [Function.comp_apply,delay,ite_eq_left (show r < x from hx')]

private theorem column_cost (G : Force) (Ω : Set Plane) (i : Fin 2) :
    mass (dx Ω) (fun y => G y i) ≤ Poincare.dirichlet Ω G := by
  refine lintegral_mono fun y => ?_
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [matrixSize, Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact Finset.single_le_sum (f := fun j => ‖G y j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

private theorem dissipation_delay {i : Fin 2} (hm : Measurable (Function.uncurry (row (column G i))))
    (r k : ℝ) :
    mass (cylinder Ω k) (row (column (delay G) i) r) ≤
      ∫⁻ x in Ioo 0 (k-r), Poincare.dirichlet Ω (G r x) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let f := fun t => Poincare.dirichlet Ω (G r (t-r))
  have hg : Measurable (Function.uncurry (column (delay G) i r)) := by
    rw [delay_col]
    exact (delay_meas hm).of_uncurry_left
  rw [row,mass_prod hg]
  calc
    _ ≤ ∫⁻ t in Ioo 0 k, (Ioo r k).indicator f t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hr : r < t
      · rw [indicator_of_mem (show t ∈ Ioo r k from ⟨hr,ht.2⟩)]
        change mass (dx Ω) (fun y => delay G r t y i) ≤ f t
        rw [delay,ite_eq_left hr]
        exact column_cost _ _ _
      · simp [column,delay,hr,mass]
    _ ≤ ∫⁻ t, (Ioo r k).indicator f t := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioo]
      have hset : (fun t => t + -r) ⁻¹' Ioo 0 (k-r) = Ioo r k := by
        ext t
        simp [← sub_eq_add_neg]
      rw [← hset]
      exact (measurePreserving_add_right volume (-r)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addRight _) (fun x => Poincare.dirichlet Ω (G r x)) _

theorem ProjectedRegular.energy (hp : ProjectedRegular K T) (hl : MildWeak.Laws K T)
    (ht : Testing K) : ProjectedEnergy K T := by
  intro a ha h hc hh e he
  let Ω := exterior K a
  obtain ⟨V,G,hV,hG,ho⟩ := hp a ha h hc hh e he
  have hb (r k : ℝ) (hk : 0 < k) :
      kinetic Ω (V r) k + (∫⁻ x in Ioo 0 k, Poincare.dirichlet Ω (G r x)) ≤ mass (dx Ω) e := by
    obtain ⟨hu,he₀,heq⟩ := ho r
    have hm : MeasurableSpeed (speedAt h r) :=
      ⟨hh.1.comp (measurable_id.add measurable_const),fun _ => hh.2 _⟩
    have hf := projected_forced hl ha hc hh he hk (hu k hk) heq
    refine (tested_orbit ht ha hm hk (hu k hk) hf).trans ?_
    rw [← sq_norm he.aestronglyMeasurable]
    exact pow_le_pow_left₀ bot_le he₀ 2
  refine ⟨delay V,delay G,⟨delay_meas hV,fun i => by rw [delay_col]; exact delay_meas (hG i),
    fun r t hrt => by simp [delay,hrt.not_gt], ?_, ?_, ?_,fun r => trace_delay (ho r).1,
    fun r => weak_delay (ho r).1⟩, ?_⟩
  · intro r t
    by_cases hr : r < t
    · rw [delay,ite_eq_left hr]
      have hx := sub_pos.mpr hr
      exact ((ho r).1 _ hx).sol _ ⟨hx.le,le_rfl⟩
    · simp [delay,hr,Solenoidal]
  · intro r t
    by_cases hr : r < t
    · rw [delay,ite_eq_left hr,← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2),
        ENNReal.rpow_two,ENNReal.rpow_two,sq_norm he.aestronglyMeasurable]
      exact le_self_add.trans (hb r _ (sub_pos.mpr hr))
    · simp [delay,hr]
  · intro i r k _
    refine (dissipation_delay (hG i) r k).trans ?_
    rcases lt_or_ge 0 (k-r) with hx|hx
    · exact le_add_self.trans (hb r _ hx)
    · simp [Ioo_eq_empty_of_le hx]
  · intro r _ t hrt
    rw [delay,ite_eq_left hrt]
    simpa only [sub_add_cancel] using (ho r).2.2 (t-r) (sub_pos.mpr hrt)

/-- Replace the impulse assumption by qualitative projected regularity,
the single-field spatial laws and the standard zero-boundary energy test. -/
theorem ProjectedRegular.projected (hp : ProjectedRegular K T)
    (hl : MildWeak.Laws K T) (ht : Testing K) : Projected K T :=
  (hp.energy hl ht).projected hl

theorem ProjectedRegular.of_spatial (hp : ProjectedRegular K T)
    (ht : Testing K) (hl : MildWeak.SpatialLaws K T) (hw : Window K T)
    (hq : Window.Helmholtz K Q) (hid : Smoothing.Projected K T Q)
    (hc : Window.Composition K T) : Projected K T :=
  hp.projected (hl.laws hw hq hid hc) ht

end Finn.LiftMild
