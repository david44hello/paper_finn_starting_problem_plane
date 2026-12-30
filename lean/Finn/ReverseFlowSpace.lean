-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ReverseFlowVersion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ReverseFlow

/-! The operator laws are identities of spatial a.e. classes. For a
product-measurability conclusion about the given functions, use the
usual spatially continuous representatives at strictly positive lags.
No time regularity of these representatives is assumed. -/

open Metric EnergyTest

variable {Ω K : Set Plane} {T : Evolution} {Q : Window.Projection}
  {a t r : ℝ} {h : Speed} {v : Flow} {g : Field}

private theorem ball_limit (ho : IsOpen Ω) {y : Plane} (hy : y ∈ Ω)
    {f : Plane → ℝ} (hc : ContinuousWithinAt f Ω y)
    (hi : ∀ ρ : ℝ, IntegrableOn f (ball y ρ) (dx Ω)) :
    Tendsto (fun ρ => ⨍ x in ball y ρ, f x ∂dx Ω) (𝓝[>] 0) (𝓝 (f y)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hy) ((hc.continuousAt (ho.mem_nhds hy)).preimage_mem_nhds
      (ball_mem_nhds (f y) he)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ρ hρ hρδ
  have hsub := (ball_subset_ball (x := y) hρδ.le).trans H
  have hpos : dx Ω (ball y ρ) ≠ 0 := by
    rw [dx, Measure.restrict_apply measurableSet_ball,
      inter_eq_self_of_subset_left (hsub.trans inter_subset_left)]
    exact (measure_ball_pos volume y hρ).ne'
  have hfin : dx Ω (ball y ρ) ≠ ⊤ :=
    ((Measure.restrict_le_self _).trans_lt measure_ball_lt_top).ne
  obtain ⟨x,hx,hx'⟩ := exists_le_setAverage hpos hfin (hi ρ)
  obtain ⟨z,hz,hz'⟩ := exists_setAverage_le hpos hfin (hi ρ)
  have h₁ := (abs_lt.mp (show |f x - f y| < ε by
    rw [← Real.dist_eq]; exact (hsub hx).2)).1
  have h₂ := (abs_lt.mp (show |f z - f y| < ε by
    rw [← Real.dist_eq]; exact (hsub hz).2)).2
  rw [Real.dist_eq, abs_lt]
  exact ⟨h₁.trans_le (sub_le_sub hx' le_rfl), (sub_le_sub hz' le_rfl).trans_lt h₂⟩

private theorem evaluation (ho : IsOpen Ω)
    (hv : ∀ s, MemLp (v s) 2 (dx Ω)) (hc : ∀ s, ContinuousOn (v s) Ω)
    (hm : ∀ f : Field, MemLp f 2 (dx Ω) → Measurable (fun s => pairing Ω f (v s)))
    {y : Plane} (hy : y ∈ Ω) : Measurable (fun s => v s y) := by
  apply (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (f := fun s i => v s y i)
  refine Measurable.of_eval fun i => ?_
  let b : Vec := EuclideanSpace.single i 1
  let w (ρ : ℝ) : Field := (ball y ρ).indicator (fun _ => b)
  have hw (ρ : ℝ) : MemLp (w ρ) 2 (dx Ω) :=
    (memLp_indicator_const (μ := volume) 2 measurableSet_ball.nullMeasurableSet
      b (.inr measure_ball_lt_top.ne)).restrict _
  let F (s : ℝ) (x : Plane) := inner ℝ b (v s x)
  have he (s ρ : ℝ) : (ball y ρ).indicator (F s) =
      fun x => inner ℝ (w ρ x) (v s x) := by
    funext x
    by_cases hx : x ∈ ball y ρ <;> simp [w, F, hx]
  have hi (s ρ : ℝ) : IntegrableOn (F s) (ball y ρ) (dx Ω) := by
    rw [← integrable_indicator_iff measurableSet_ball, he]
    exact Tested.integrable_inner (hw ρ) (hv s)
  have hmeas (ρ : ℝ) : Measurable (fun s => ⨍ x in ball y ρ, F s x ∂dx Ω) := by
    simp_rw [setAverage_eq, ← integral_indicator measurableSet_ball, he]
    exact (measurable_const (a := ((dx Ω).real (ball y ρ))⁻¹)).smul (hm _ (hw ρ))
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ)) hmeas (tendsto_pi_nhds.mpr fun s => ?_)
  have hl := ball_limit ho hy (f := F s) (continuousWithinAt_const.inner (hc s y hy)) (hi s)
  have hval : F s y = v s y i := by simp [F, b, EuclideanSpace.inner_single_left]
  rw [hval] at hl
  exact hl

theorem joint_of_continuous (ho : IsOpen Ω)
    (hv : ∀ s, MemLp (v s) 2 (dx Ω)) (hc : ∀ s, ContinuousOn (v s) Ω)
    (hm : ∀ f : Field, MemLp f 2 (dx Ω) → Measurable (fun s => pairing Ω f (v s)))
    (r : ℝ) : AEStronglyMeasurable (Function.uncurry v) (cylinder Ω r) := by
  let U : Ω → ℝ → Vec := fun y s => v s y
  have hU : Measurable (Function.uncurry U) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun s => continuousOn_iff_continuous_domRestrict.mp (hc s))
      (fun y => evaluation ho hv hc hm y.property)
  let D := {p : ℝ × Plane | p.2 ∈ Ω}
  have hD : MeasurableSet D := measurable_snd ho.measurableSet
  let j : D → Ω × ℝ := fun p => (⟨p.val.2,p.property⟩,p.val.1)
  have hj : Measurable j := (measurable_subtypeVal.snd.subtype_mk).prodMk measurable_subtypeVal.fst
  obtain ⟨u,hu,he⟩ := (MeasurableEmbedding.subtypeVal hD).exists_measurable_extend
    (hU.comp hj) (fun _ => inferInstance)
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  refine hu.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem ho.measurableSet)] with p hp
  exact congrFun he (⟨p,hp⟩ : D)

/-- A choice of spatial representatives only, on positive lags. -/
def ContinuousSlices (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ g : Field,
    SmoothTest (exterior K a) g → (∀ y, divV g y = 0) → ∀ s < t,
      ContinuousOn (T.adjoint a h t s g) (exterior K a)

private def positive (T : Evolution) (a : ℝ) (h : Speed) (t : ℝ) (g : Field) : Flow :=
  fun s => (Iio t).indicator (fun x => T.adjoint a h t x g) (t-s)

private theorem positive_data (hw : Window K T) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (t : ℝ)
    (hg' : Datum (exterior K a) g) :
    let v := positive T a h t g
    let Ω := exterior K a
    (∀ s, MemLp (v s) 2 (dx Ω)) ∧
      ∀ f : Field, MemLp f 2 (dx Ω) → Measurable (fun s => pairing Ω f (v s)) := by
  refine ⟨?_,?_⟩
  · intro s
    by_cases h : t-s ∈ Iio t
    · rw [positive, indicator_of_mem h]
      exact (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh h hg'.1 hg'.2).2
    · rw [positive, indicator_of_notMem h]
      exact MemLp.zero
  · intro f hf
    convert (measurable_row hw hs hq hc hd hwg hF ha hh t hg' hf).comp
      (measurable_const.sub measurable_id : Measurable (fun s : ℝ => t-s)) using 1
    funext s
    by_cases h : t-s ∈ Iio t <;> simp [Function.comp, positive, h, pairing]

theorem joint (ho : IsOpen (exterior K a)) (hw : Window K T) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) (hrep : ContinuousSlices K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (t : ℝ)
    (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0) (r : ℝ) :
    AEStronglyMeasurable (Function.uncurry (path T a h t g)) (cylinder (exterior K a) r) := by
  let Ω := exterior K a
  let v := positive T a h t g
  obtain ⟨hv,hm⟩ := positive_data hw hs hq hc hd hwg hF ha hh t (Geometry.datum_of_smoothTest hg hdiv)
  have hcont (s : ℝ) : ContinuousOn (v s) Ω := by
    by_cases h : t-s ∈ Iio t
    · rw [show v s = _ from indicator_of_mem h _]
      exact hrep a ha _ hh t g hg hdiv _ h
    · rw [show v s = 0 from indicator_of_notMem h _]
      exact continuousOn_const
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  refine (joint_of_continuous ho hv hcont hm r).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with p hp
  exact congrFun (indicator_of_mem (mem_Iio.mpr (sub_lt_self t hp.1))
    (fun x => T.adjoint a h t x g)) p.2

/-- The representative chosen by countably many spatial averages.
No evolution laws are required of this auxiliary family. -/
def chosen (K : Set Plane) (T : Evolution) : Evolution :=
  { T with adjoint := fun a h t s g => version (exterior K a) (T.adjoint a h t s g) }

theorem chosen_same (hK : Body K) (hw : Window K T) (h₀ : Adjoint.Diagonal K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (t : ℝ)
    (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0) :
    Same (exterior K a) (path T a h t g) (path (chosen K T) a h t g) := by
  intro s hs
  have hg' := Geometry.datum_of_smoothTest hg hdiv
  have hv : MemLp (path T a h t g s) 2 (dx (exterior K a)) := by
    rcases hs.eq_or_lt with he|hp
    · subst s
      simpa [path] using hg'.1.ae_eq (h₀ a ha h hh t g hg hdiv).symm
    exact path_two hw ha hh t hg' hp
  exact (version_ae (Tested.measurable_exterior hK a) hv).symm

theorem chosen_joint (hK : Body K) (hw : Window K T) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (t : ℝ) (hg : Datum (exterior K a) g) (r : ℝ) :
    AEStronglyMeasurable (Function.uncurry (path (chosen K T) a h t g))
      (cylinder (exterior K a) r) := by
  have : SFinite (dx (exterior K a)) := by unfold dx; infer_instance
  obtain ⟨hv,hm⟩ := positive_data hw hs hq hc hd hwg hF ha hh t hg
  refine (version_meas (Tested.measurable_exterior hK a) hv hm).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with p hp
  simp only [positive, indicator_of_mem (mem_Iio.mpr (sub_lt_self t hp.1)),
    Function.uncurry, path, chosen]

end Finn.ReverseFlow
