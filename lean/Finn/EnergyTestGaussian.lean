-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestError
public import Finn.FreeLiftContinuity
public import Finn.CapacityFree

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

open Adjoint Capacity

variable {Ω : Set Plane} {h : Speed} {r s t : ℝ} {g : Field}

/-! The Gaussian with fixed probability measure also represents lag zero.
Translations and spatial differentiation preserve the L² contraction. -/

private def offset (h : Speed) (t s : ℝ) (z : Plane) :=
  (drift h t s, 0) - Real.sqrt s • z

private def avg (h : Speed) (t : ℝ) (g : Field) : Flow :=
  fun s y => ∫ z, g (offset h t s z + y) ∂heatMeasure 1

private theorem avg_eq (h : Speed) (t : ℝ) (g : Field) (hs : 0 ≤ s) :
    freeAdjoint h t s g = avg h t g s := by
  funext y
  rcases hs.eq_or_lt with he|hp
  · subst s
    have := probability_heatMeasure (τ := 1) one_pos
    simp [freeAdjoint, avg, offset, drift, show ((0, 0) : Plane) = 0 from rfl]
  · rw [freeAdjoint_eq_average hp, FreeLift.rescale hp]
    rfl

private theorem cont_offset (h : Speed) (t s : ℝ) : Continuous (offset h t s) :=
  by unfold offset; fun_prop

private theorem cont_avg (hh : MeasurableSpeed h) (t : ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Continuous (Function.uncurry (avg h t g)) := by
  have := probability_heatMeasure (τ := 1) one_pos
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
  refine continuous_of_dominated (F := fun p : ℝ × Plane => fun z =>
    g (offset h t p.1 z + p.2)) (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · exact fun p => (hg.comp ((cont_offset h t p.1).add continuous_const)).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hC _
  · have hd := (drift_lipschitz hh t).continuous
    refine ae_of_all _ fun z => hg.comp (f := fun p : ℝ × Plane => offset h t p.1 z + p.2) ?_
    exact (((hd.comp continuous_fst).prodMk continuous_const).sub
      (continuous_fst.sqrt.smul continuous_const)).add continuous_snd

private theorem int_translate {E : Type} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) (hc : HasCompactSupport f)
    (h : Speed) (t s : ℝ) (y : Plane) :
    Integrable (fun z => f (offset h t s z + y)) (heatMeasure 1) := by
  have := probability_heatMeasure (τ := 1) one_pos
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact Integrable.of_bound (hf.comp ((cont_offset h t s).add continuous_const)).aestronglyMeasurable
    C (ae_of_all _ fun _ => hC _)

theorem free_dx (hg : SmoothTest Ω g) (h : Speed) (t : ℝ) (hs : 0 ≤ s) (i : Fin 2) :
    Dx i (freeAdjoint h t s g) = freeAdjoint h t s (Dx i g) := by
  have := probability_heatMeasure (τ := 1) one_pos
  have hd := hg.1.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hg.2.1.fderiv ℝ).exists_bound_of_continuous hd
  rw [avg_eq h t _ hs, avg_eq h t _ hs]
  funext y
  have hi := int_translate hd (hg.2.1.fderiv ℝ) h t s y
  have he : HasFDerivAt (avg h t g s)
      (∫ z, fderiv ℝ g (offset h t s z + y) ∂heatMeasure 1) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y z => g (offset h t s z + y))
      (F' := fun y z => fderiv ℝ g (offset h t s z + y)) (bound := fun _ => C)
      univ_mem (Eventually.of_forall (fun x => (int_translate hg.1.continuous hg.2.1 h t s x).1))
      (int_translate hg.1.continuous hg.2.1 h t s y) hi.1
      (ae_of_all _ fun _ _ _ => hC _) (integrable_const _) ?_
    refine ae_of_all _ fun z x _ => ?_
    simpa using! (hg.1.differentiable (by simp) (offset h t s z + x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_add (offset h t s z))
  rw [Dx, he.fderiv]
  exact (ContinuousLinearMap.apply ℝ Vec (axis i)).integral_comp_comm hi |>.symm

theorem free_mem (hh : MeasurableSpeed h) (t r : ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) (Ω : Set Plane) :
    MemLp (Function.uncurry (fun s => freeAdjoint h t s g)) 2 (cylinder Ω r) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hm : AEStronglyMeasurable (Function.uncurry (fun s => freeAdjoint h t s g))
      (cylinder Ω r) := by
    apply (cont_avg hh t hg hc).aestronglyMeasurable.congr
    filter_upwards [lift_ae (r := r) (Ω := Ω) (ae_restrict_mem measurableSet_Ioo)] with p hp
    exact congrFun (avg_eq h t g hp.1.le).symm _
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by finiteness) hm,
    ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  rw [lintegral_prod _ (hm.eNorm.pow_const (2 : ℕ))]
  have hg' : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hc
  refine lt_of_le_of_lt (b := ∫⁻ _s in Ioo 0 r, eLpNorm g 2 volume ^ 2) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hf := memLp_freeAdjoint hg hc h t hs.1.le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by finiteness)
    simp only [Function.uncurry, dx]
    rw [← EnergyUnique.norm_two_sq (hf.restrict Ω).aestronglyMeasurable]
    exact pow_le_pow_left₀ bot_le ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (freeAdjoint_le hg h t hs.1.le (by norm_num) (by finiteness))) 2
  · rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hg'.eLpNorm_lt_top) ENNReal.ofReal_lt_top

/-- Continuity against an arbitrary L² test follows by truncation to finite
measure. This uses the uniform L² bound for the tails and the uniform
pointwise bound on the pieces of finite measure. -/
theorem free_weak (hh : MeasurableSpeed h) (t r : ℝ) (hg : SmoothTest Ω g)
    (v : Field) (hv : MemLp v 2 (dx Ω)) :
    ContinuousOn (fun s => pairing Ω (freeAdjoint h t s g) v) (Icc 0 r) := by
  let u := fun s => freeAdjoint h t s g
  have hg' : MemLp g 2 volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  have hu (s : ℝ) (hs : s ∈ Icc 0 r) : MemLp (u s) 2 (dx Ω) :=
    (memLp_freeAdjoint hg.1.continuous hg.2.1 h t hs.1 (by norm_num) (by finiteness)).restrict Ω
  let δ := fun n : ℕ => ENNReal.ofReal (1 / (n + 1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  choose S hm hf hb using fun n => hv.exists_eLpNorm_indicator_compl_lt (by finiteness)
    (show δ n ≠ 0 by unfold δ; positivity)
  let F := fun n s => pairing Ω (u s) ((S n).indicator v)
  have ht : TendstoUniformlyOn F (fun s => pairing Ω (u s) v) atTop (Icc 0 r) := by
    apply EMetric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have he := ENNReal.Tendsto.const_mul hδ
      (Or.inr hg'.eLpNorm_lt_top.ne)
    rw [mul_zero] at he
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn s hs
    have hi := hv.indicator (hm n).nullMeasurableSet
    have hsub : pairing Ω (u s) v - F n s = pairing Ω (u s) ((S n)ᶜ.indicator v) := by
      unfold F pairing
      rw [← integral_sub (inner_integrable (hu s hs) hv) (inner_integrable (hu s hs) hi)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ S n <;> simp [hy]
    rw [eDist_eq_eNorm_sub, hsub]
    have hw := hv.indicator (hm n).compl.nullMeasurableSet
    have hpair := Window.pairing_le (Ω := Ω) (f := u s) (g := (S n)ᶜ.indicator v)
      (show Real.HolderConjugate 2 2 by constructor <;> norm_num)
      (by simpa using hu s hs) (by simpa using hw.eLpNorm_lt_top)
    norm_num only [ENNReal.ofReal_ofNat] at hpair
    have hL : eLpNorm (u s) 2 (dx Ω) ≤ eLpNorm g 2 volume :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (freeAdjoint_le hg.1.continuous h t hs.1 (by norm_num) (by finiteness))
    exact lt_of_le_of_lt (hpair.trans (mul_le_mul' hL (hb n).le)) hn
  refine ht.continuousOn (Eventually.frequently (Eventually.of_forall fun n => ?_))
  have : IsFiniteMeasure ((dx Ω).restrict (S n)) :=
    ⟨by simpa using hf n⟩
  have hi : Integrable ((S n).indicator v) (dx Ω) :=
    (integrable_indicator_iff (hm n)).mpr ((hv.restrict (S n)).integrable (by norm_num))
  obtain ⟨M, _, hM⟩ := free_bounded hg h t
  unfold F pairing
  refine continuousOn_of_dominated (bound := fun y => M * ‖(S n).indicator v y‖) ?_ ?_
    (hi.norm.const_mul _) ?_
  · exact fun s hs => (hu s hs).aestronglyMeasurable.inner hi.aestronglyMeasurable
  · exact fun s hs => ae_of_all _ fun y => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM s hs.1 y) (norm_nonneg _))
  · refine ae_of_all _ fun y => ContinuousOn.inner ?_ continuousOn_const
    have hc : Continuous (fun s => avg h t g s y) :=
      (cont_avg hh t hg.1.continuous hg.2.1).comp (continuous_id.prodMk continuous_const)
    exact hc.continuousOn.congr (fun s hs => congrFun (avg_eq h t g hs.1) y)

/-- Regularity on the fluid of the translated free solution, including
weak continuity at the initial time and the L² gradient bound. -/
theorem free_regular (hh : MeasurableSpeed h) (t r : ℝ) (hg : SmoothTest Ω g) :
    Regularity Ω r (fun s => freeAdjoint h t s g) := by
  have hg' : MemLp g 2 volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  refine ⟨(free_mem hh t r hg.1.continuous hg.2.1 Ω).aestronglyMeasurable,
    lt_of_le_of_lt (iSup₂_le fun s hs => ?_) hg'.eLpNorm_lt_top, ?_, free_weak hh t r hg⟩
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (freeAdjoint_le hg.1.continuous h t hs.1 (by norm_num) (by finiteness))
  · refine memLp_pi_iff.mpr fun i => ?_
    have hc : Continuous (Dx i g) :=
      (hg.1.continuous_fderiv (by simp)).clm_apply continuous_const
    apply (free_mem hh t r hc (hg.2.1.fderiv_apply ℝ (axis i)) Ω).ae_eq
    filter_upwards [lift_ae (r := r) (Ω := Ω) (ae_restrict_mem measurableSet_Ioo)] with p hp
    exact congrFun (free_dx hg h t hp.1.le i).symm p.2

theorem free_continuousOn (hh : MeasurableSpeed h) (t : ℝ)
    (hg : SmoothTest Ω g) (y : Plane) :
    ContinuousOn (fun s => freeAdjoint h t s g y) (Ici 0) := by
  have hc : Continuous (fun s => avg h t g s y) :=
    (cont_avg hh t hg.1.continuous hg.2.1).comp (continuous_id.prodMk continuous_const)
  exact hc.continuousOn.congr (fun s hs => congrFun (avg_eq h t g hs) y)

end Finn.EnergyTest
