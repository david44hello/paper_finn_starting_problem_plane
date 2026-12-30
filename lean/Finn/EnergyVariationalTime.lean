-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.EnergyTestEquation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.EnergyVariational

open EnergyTest

/-! A centered difference argument on a finite time interval. The source is
extended by zero. Its correlations with fixed L² fields are continuous in
the lag, including lag zero, by continuity of translation on space-time L². -/

variable {Ω : Set Plane} {s h : ℝ} {a b : Flow}

def clip (s : ℝ) (a : Flow) : Flow := (Ioo 0 s).indicator a

private abbrev full (Ω : Set Plane) : Measure (ℝ × Plane) := volume.prod (dx Ω)

private theorem clip_mem (ha : MemLp (Function.uncurry a) 2 (cylinder Ω s)) :
    MemLp (Function.uncurry (clip s a)) 2 (full Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have he : Function.uncurry (clip s a) =
      (Ioo 0 s ×ˢ (univ : Set Plane)).indicator (Function.uncurry a) := by
    ext ⟨t,y⟩
    by_cases ht : t ∈ Ioo 0 s <;> simp [clip, ht]
  rw [he, memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet]
  rwa [EnergyTest.cylinder, Measure.restrict_prod_eq_prod_univ] at ha

private def shift (h : ℝ) : C(ℝ × Plane, ℝ × Plane) :=
  ⟨fun p => (p.1 + h, p.2), by fun_prop⟩

private theorem shift_mp (Ω : Set Plane) (h : ℝ) :
    MeasurePreserving (shift h) (full Ω) (full Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (measurePreserving_add_right volume h).prod (MeasurePreserving.id (dx Ω))

private theorem shifted_mem (ha : MemLp (Function.uncurry a) 2 (cylinder Ω s)) (h : ℝ) :
    MemLp (fun p : ℝ × Plane => clip s a (p.1+h) p.2) 2 (full Ω) :=
  (clip_mem ha).comp_measurePreserving (shift_mp Ω h)

def corr (Ω : Set Plane) (s : ℝ) (a b : Flow) (h : ℝ) :=
  ∫ t in Ioo 0 s, pairing Ω (clip s a (t+h)) (b t)

theorem corr_int (ha : MemLp (Function.uncurry a) 2 (cylinder Ω s))
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω s)) (h : ℝ) :
    IntegrableOn (fun t => pairing Ω (clip s a (t+h)) (b t)) (Ioo 0 s) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (inner_integrable ((shifted_mem ha h).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)) hb).integral_prod_left

theorem corr_zero (ha : MemLp (Function.uncurry a) 2 (cylinder Ω s))
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω s)) :
    corr Ω s a b 0 = ∫ p, inner ℝ (a p.1 p.2) (b p.1 p.2) ∂cylinder Ω s := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  refine Eq.trans ?_ (integral_prod _ (inner_integrable ha hb)).symm
  unfold corr
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [add_zero, clip, indicator_of_mem ht]
  rfl

theorem corr_continuous (ha : MemLp (Function.uncurry a) 2 (cylinder Ω s))
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω s)) :
    Continuous (corr Ω s a b) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have : IsLocallyFiniteMeasure (dx Ω) := by unfold dx; infer_instance
  have hc : Continuous shift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ × Plane => (p.2.1 + p.1, p.2.2))
    fun_prop
  let A := (clip_mem ha).toLp _
  let B := (clip_mem hb).toLp _
  have hA := (continuous_const (y := A)).compMeasurePreservingLp hc (shift_mp Ω)
    (by finiteness)
  refine (hA.inner (𝕜 := ℝ) (continuous_const (y := B))).congr ?_
  intro h
  change inner ℝ ((shifted_mem ha h).toLp _) ((clip_mem hb).toLp _) = _
  rw [L2.inner_def]
  have he := inner_integrable (shifted_mem ha h) (clip_mem hb)
  refine Eq.trans (b := ∫ p, inner ℝ (clip s a (p.1+h) p.2) (clip s b p.1 p.2) ∂full Ω)
    (integral_congr_ae ?_) ?_
  · filter_upwards [(shifted_mem ha h).coeFn_toLp, (clip_mem hb).coeFn_toLp] with p hp hq
    rw [hp, hq]
    rfl
  refine (integral_prod _ he).trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo 0 s) (fun t ht => by simp [Function.uncurry, clip, ht]), corr]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [Function.uncurry, clip, indicator_of_mem ht, pairing]



/-- Fubini for the clipped source. The new lag variable runs over a finite
interval. The shear preserves measure before restriction in the time variable. -/
theorem corr_fubini (ha : MemLp (Function.uncurry a) 2 (cylinder Ω s))
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω s)) (h : ℝ) :
    IntegrableOn (fun t => ∫ z in Ioo (-h) h, pairing Ω (clip s a (t+z)) (b t)) (Ioo 0 s) ∧
    (∫ t in Ioo 0 s, ∫ z in Ioo (-h) h, pairing Ω (clip s a (t+z)) (b t)) =
      ∫ z in Ioo (-h) h, corr Ω s a b z := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let μ := volume.restrict (Ioo (-h) h)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hmp : MeasurePreserving (fun p : ℝ × ℝ × Plane => (p.1, shift p.1 p.2))
      (μ.prod (full Ω)) (μ.prod (full Ω)) :=
    (MeasurePreserving.id μ).skew_product (g := fun z p => shift z p)
      (by change Measurable (fun p : ℝ × ℝ × Plane => (p.2.1 + p.1, p.2.2)); fun_prop)
      (ae_of_all _ fun z => (shift_mp Ω z).map_eq)
  have ha' := ((clip_mem ha).comp_snd μ).comp_measurePreserving hmp
  have ha'' : MemLp (fun p : (ℝ × ℝ) × Plane => clip s a (p.1.2 + p.1.1) p.2) 2
      ((μ.prod (volume.restrict (Ioo 0 s))).prod (dx Ω)) :=
    (ha'.mono_measure (Measure.prod_mono le_rfl
      (Measure.prod_mono Measure.restrict_le_self le_rfl))).comp_measurePreserving
        (measurePreserving_prodAssoc μ _ _)
  have hb' := (hb.comp_snd μ).comp_measurePreserving
    (measurePreserving_prodAssoc μ _ _)
  have hi : Integrable (fun p : ℝ × ℝ => pairing Ω (clip s a (p.2+p.1)) (b p.2))
      (μ.prod (volume.restrict (Ioo 0 s))) := (inner_integrable ha'' hb').integral_prod_left
  exact ⟨hi.integral_prod_right, (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

/-- Integrating the clipped source in lag gives its integral over the
intersection of the time domain with the centered difference interval. -/
theorem clip_interval (a : Flow) (v : Field) (Ω : Set Plane) (s t h : ℝ) (hh : 0 ≤ h) :
    (∫ z in Ioo (-h) h, pairing Ω (clip s a (t+z)) v) =
      ∫ r in Ioo (max 0 (t-h)) (min s (t+h)), pairing Ω (a r) v := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (neg_le_self hh),
    intervalIntegral.integral_comp_add_left (fun x => pairing Ω (clip s a x) v),
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have he : (fun r => pairing Ω (clip s a r) v) =
      (Ioo 0 s).indicator (fun r => pairing Ω (a r) v) := by
    funext r
    by_cases hr : r ∈ Ioo 0 s
    · simp [clip, hr]
    · simp [clip, hr, pairing]
  rw [he, setIntegral_indicator measurableSet_Ioo, inter_comm, Ioo_inter_Ioo, sub_eq_add_neg]



private theorem pairing_flip (Ω : Set Plane) (v w : Field) :
    pairing Ω v w = pairing Ω w v :=
  integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

private theorem corr_even (Ω : Set Plane) (s : ℝ) (u : Flow) (h : ℝ) :
    corr Ω s u u h = corr Ω s u u (-h) := by
  have he (z : ℝ) : corr Ω s u u z =
      ∫ t, pairing Ω (clip s u (t+z)) (clip s u t) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioo 0 s) (fun t ht => by simp [clip, ht, pairing]), corr]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [clip, indicator_of_mem ht]
  rw [he, he, ← integral_add_right_eq_self
    (fun t => pairing Ω (clip s u (t + -h)) (clip s u t)) h]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by dsimp only; rw [add_neg_cancel_right, pairing_flip]

def centered (Ω : Set Plane) (s : ℝ) (u : Flow) (h t : ℝ) : ℝ :=
  pairing Ω (u (min s (t+h))) (u t) - pairing Ω (u (max 0 (t-h))) (u t)

/-- The overlap cancels by symmetry. Only one-sided endpoint integrals
remain, and each integrand has a fixed second argument. -/
theorem centered_integral {u : Flow} (hu : MemLp (Function.uncurry u) 2 (cylinder Ω s))
    (hh : 0 ≤ h) (hhs : h < s)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ef : ∀ t ∈ Icc 0 s, f t = pairing Ω (u t) (u s))
    (eg : ∀ t ∈ Icc 0 s, g t = pairing Ω (u t) (u 0)) :
    (∫ t in Ioo 0 s, centered Ω s u h t) =
      (∫ t in s-h..s, f t) - ∫ t in (0:ℝ)..h, g t := by
  let K := fun z t => pairing Ω (clip s u (t+z)) (u t)
  have hK (z) : Integrable (K z) (volume.restrict (Ioo 0 s)) := corr_int hu hu z
  have hi : IntegrableOn ((Ico (s-h) s).indicator f) (Ioo 0 s) :=
    (hf.integrableOn_Icc.mono_set Ico_subset_Icc_self).integrable_indicator
      measurableSet_Ico |>.integrableOn
  have hj : IntegrableOn ((Ioc 0 h).indicator g) (Ioo 0 s) :=
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc |>.integrableOn
  have he : centered Ω s u h =ᵐ[volume.restrict (Ioo 0 s)]
      fun t => (K h t + (Ico (s-h) s).indicator f t) -
        (K (-h) t + (Ioc 0 h).indicator g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨ht₀,ht₁⟩ := ht
    unfold centered
    congr 1
    · by_cases ht : t+h < s
      · rw [min_eq_right ht.le, indicator_of_notMem (show t ∉ Ico (s-h) s by
          intro m; linarith [m.1]), add_zero]
        simp only [K, clip, indicator_of_mem (show t+h ∈ Ioo 0 s from ⟨by linarith,ht⟩)]
      · rw [min_eq_left (le_of_not_gt ht), indicator_of_mem (show t ∈ Ico (s-h) s from
          ⟨by linarith,ht₁⟩), ef t ht', pairing_flip]
        simp [K, clip, ht, pairing]
    · by_cases ht : 0 < t-h
      · rw [max_eq_right ht.le, indicator_of_notMem (show t ∉ Ioc 0 h by
          intro m; linarith [m.2]), add_zero]
        simp only [K, clip, ← sub_eq_add_neg,
          indicator_of_mem (show t-h ∈ Ioo 0 s from ⟨ht,by linarith⟩)]
      · rw [max_eq_left (le_of_not_gt ht), indicator_of_mem (show t ∈ Ioc 0 h from
          ⟨ht₀,by linarith⟩), eg t ht', pairing_flip]
        simp [K, clip, ← sub_eq_add_neg, ht, pairing]
  rw [integral_congr_ae he]
  change (∫ t in Ioo 0 s, (K h + (Ico (s-h) s).indicator f) t -
    (K (-h) + (Ioc 0 h).indicator g) t) = _
  rw [integral_sub ((hK h).add hi) ((hK (-h)).add hj),
    integral_add' (hK h) hi, integral_add' (hK (-h)) hj,
    setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ico (s-h) s ⊆ Ioo 0 s from fun _ h' =>
      ⟨lt_of_lt_of_le (sub_pos.mpr hhs) h'.1, h'.2⟩),
    inter_eq_self_of_subset_right (show Ioc 0 h ⊆ Ioo 0 s from fun _ h' =>
      ⟨h'.1, lt_of_le_of_lt h'.2 hhs⟩),
    intervalIntegral.integral_of_le (sub_le_self _ hh), intervalIntegral.integral_of_le hh,
    integral_Ico_eq_integral_Ioc]
  have heq : (∫ t in Ioo 0 s, K h t) = ∫ t in Ioo 0 s, K (-h) t := corr_even Ω s u h
  rw [heq, add_sub_add_left_eq_sub]



private theorem compare_derivatives {f g w : ℝ → ℝ}
    (hs : 0 < s) (hf : Continuous f) (hg : Continuous g) (hw : Continuous w)
    (he : ∀ h, 0 ≤ h → h < s →
      (∫ t in s-h..s, f t) - (∫ t in (0:ℝ)..h, g t) = ∫ z in Ioo (-h) h, w z) :
    f s - g 0 = 2 * w 0 := by
  have d (v : ℝ → ℝ) (hv : Continuous v) :
      HasDerivAt (fun h => ∫ t in (0:ℝ)..h, v t) (v 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
  have df := d (fun t => f (s-t)) (by fun_prop)
  have dw := d (fun t => w (-t)) (by fun_prop)
  simp only [sub_zero] at df
  simp only [neg_zero] at dw
  have he' : (fun h => (∫ t in (0:ℝ)..h, f (s-t)) - ∫ t in (0:ℝ)..h, g t) =ᶠ[𝓝[≥] 0]
      (fun h => (∫ t in (0:ℝ)..h, w (-t)) + ∫ t in (0:ℝ)..h, w t) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)]
      with h hh hhs
    rw [intervalIntegral.integral_comp_sub_left, sub_zero,
      intervalIntegral.integral_comp_neg, neg_zero, he h hh hhs,
      intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable _ _)
        (hw.intervalIntegrable _ _), intervalIntegral.integral_of_le (neg_le_self hh),
      integral_Ioc_eq_integral_Ioo]
  have hL := (df.sub (d g hg)).hasDerivWithinAt (s := Ici 0)
  have hR := (dw.add (d w hw)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem he'
    (show (0:ℝ) ∈ Ici 0 from le_rfl)
  rw [two_mul, ← hL.derivWithin (uniqueDiffWithinAt_Ici 0),
    ← hR.derivWithin (uniqueDiffWithinAt_Ici 0)]
  rfl

/-- Energy by centered differences. Weak continuity only enters in the two
scalar endpoint pairings. The identity on the right averages the work of
the source against the velocity at lag zero. -/
theorem centered_energy {u : Flow} {w : ℝ → ℝ} (hs : 0 < s)
    (hu : MemLp (Function.uncurry u) 2 (cylinder Ω s))
    (hc : ∀ x ∈ Icc 0 s, ContinuousOn (fun t => pairing Ω (u t) (u x)) (Icc 0 s))
    (hw : Continuous w)
    (he : ∀ h, 0 ≤ h → (∫ t in Ioo 0 s, centered Ω s u h t) = ∫ z in Ioo (-h) h, w z) :
    pairing Ω (u s) (u s) - pairing Ω (u 0) (u 0) = 2 * w 0 := by
  let F := fun x => IccExtend hs.le ((Icc 0 s).domRestrict (fun t => pairing Ω (u t) (u x)))
  have hF (x) (hx : x ∈ Icc 0 s) : Continuous (F x) :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp (hc x hx))
  have eF (x t) (ht : t ∈ Icc 0 s) : F x t = pairing Ω (u t) (u x) :=
    IccExtend_of_mem hs.le _ ht
  have h₀ := hF 0 (left_mem_Icc.mpr hs.le)
  have h₁ := hF s (right_mem_Icc.mpr hs.le)
  rw [← eF s s (right_mem_Icc.mpr hs.le), ← eF 0 0 (left_mem_Icc.mpr hs.le)]
  exact compare_derivatives hs h₁ h₀ hw fun h hh hhs =>
    (centered_integral hu hh hhs h₁ h₀ (eF s) (eF 0)).symm.trans (he h hh)


end Finn.EnergyVariational
