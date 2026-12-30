-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusBuildSpace
public import Finn.AnnulusBuildTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.AnnulusBuild

/-! Bochner superposition of individual orbits in the fixed exterior.
The differentiated integral omits the trace term, so no derivative of
the Stieltjes integrator occurs. -/

def rate (Ω : Set Plane) (h : Speed) (g : Field) (t : ℝ) : Four Ω →L[ℝ] ℝ :=
  observe Ω (lap g) + h t • observe Ω (Dx 0 g)

theorem rate_apply (Ω : Set Plane) (h : Speed) (g : Field) (t : ℝ) (v : Four Ω) :
    rate Ω h g t v = observe Ω (lap g) v + h t * observe Ω (Dx 0 g) v := rfl

structure Orbit {Ω : Set Plane} (h : Speed) (s : ℝ) (U : ℝ → Four Ω) : Prop where
  sol : ∀ t > s, Sol (U t)
  diff : ∀ t > s, ∀ g, SmoothTest Ω g → (∀ y, divV g y = 0) →
    HasDerivAt (fun x => observe Ω g (U x)) (rate Ω h g t (U t)) t

structure Family {Ω : Set Plane} (h : Speed) (A : ℝ → Four Ω)
    (U : ℝ → ℝ → Four Ω) : Prop where
  cont : Continuous A
  row : ∀ t u, u < t → Tendsto (U t) (𝓝[>] u) (𝓝 (U t u))
  bound : ∀ s b : ℝ, s < b → ∃ C : ℝ, 0 ≤ C ∧
    ∀ u ∈ Ioo s b, ∀ t ∈ Ioc u b, ‖U t u‖ ≤ C
  orbit : ∀ u, Orbit h u (fun t => U t u)
  trace : ∀ u, ∀ g, SmoothTest Ω g → (∀ y, divV g y = 0) →
    Tendsto (fun x => observe Ω g (U x u)) (𝓝[>] u) (𝓝 (observe Ω g (A u)))

variable {Ω : Set Plane} {h : Speed} {s t : ℝ} {g : Field}
  {A : ℝ → Four Ω} {U : ℝ → ℝ → Four Ω}

def accumulate (U : ℝ → ℝ → Four Ω) (μ : Measure ℝ) (s t : ℝ) : Four Ω :=
  ∫ u in Ioo s t, U t u ∂μ

namespace Family

variable (H : Family h A U) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
include H

omit [IsLocallyFiniteMeasure μ] in
private theorem measurable (s t : ℝ) :
    AEStronglyMeasurable (U t) (μ.restrict (Ioo s t)) := by
  have hr : IsRightContinuous ((Iio t).indicator (U t)) := by
    intro u
    by_cases hu : u < t
    · unfold ContinuousWithinAt
      rw [indicator_of_mem (mem_Iio.mpr hu)]
      refine (H.row t u hu).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with x hx
      exact (indicator_of_mem (mem_Iio.mpr hx) _).symm
    · unfold ContinuousWithinAt
      rw [indicator_of_notMem (show u ∉ Iio t from hu)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (indicator_of_notMem (show x ∉ Iio t from fun h => hu (lt_trans hx h)) _).symm
  refine hr.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact indicator_of_mem (mem_Iio.mpr hu.2) _

theorem integrable (ht : s < t) : IntegrableOn (U t) (Ioo s t) μ := by
  obtain ⟨C,_,hc⟩ := H.bound s t ht
  refine IntegrableOn.of_bound ((measure_mono Ioo_subset_Icc_self).trans_lt
    isCompact_Icc.measure_lt_top) (H.measurable μ s t) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact hc u hu t ⟨hu.2,le_rfl⟩

theorem sol (ht : s < t) : Sol (accumulate U μ s t) := by
  intro φ hφ
  rw [accumulate, ← ContinuousLinearMap.integral_comp_comm _ (H.integrable μ ht)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (H.orbit u).sol t hu.2 φ hφ

theorem tested (ht : s < t) (L : Four Ω →L[ℝ] ℝ) :
    IntegrableOn (fun u => L (U t u)) (Ioo s t) μ ∧
    L (accumulate U μ s t) = ∫ u in Ioo s t, L (U t u) ∂μ :=
  ⟨L.integrable_comp (H.integrable μ ht), (L.integral_comp_comm (H.integrable μ ht)).symm⟩

theorem diff [NullSingletonClass μ] (hh : Continuous h) (ht : s < t)
    (hg : SmoothTest Ω g) (hd : ∀ y, divV g y = 0) :
    HasDerivAt (fun x => observe Ω g (accumulate U μ s x) -
      ∫ u in Ioo s x, observe Ω g (A u) ∂μ)
      (rate Ω h g t (accumulate U μ s t)) t := by
  let L := observe Ω g
  let D := rate Ω h g
  have hc : Continuous D := continuous_const.add (hh.smul continuous_const)
  let F := fun x u => L (U x u) - L (A u)
  let G := fun x u => D x (U x u)
  have hi (x : ℝ) : IntegrableOn (fun u => L (A u)) (Ioo s x) μ :=
    (L.continuous.comp H.cont).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he (x : ℝ) (hx : s < x) :
      L (accumulate U μ s x) - (∫ u in Ioo s x, L (A u) ∂μ) =
        ∫ u in Ioo s x, F x u ∂μ := by
    rw [(H.tested μ hx L).2]
    exact (integral_sub (H.tested μ hx L).1 (hi x)).symm
  let b := t+1
  have hst : t ∈ Ioo s b := ⟨ht,lt_add_one t⟩
  obtain ⟨C,hC,hb⟩ := H.bound s b (ht.trans hst.2)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc s b) hc.continuousOn
  have hB₀ := (norm_nonneg _).trans (hB t (Ioo_subset_Icc_self hst))
  rw [(H.tested μ ht (rate Ω h g t)).2]
  refine HasDerivAt.congr_of_eventuallyEq (f := fun x => ∫ u in Ioo s x, F x u ∂μ)
    (deriv_integral (d := G) hst (mul_nonneg hB₀ hC) ?_ (H.tested μ ht (D t)).1 ?_ ?_ ?_) ?_
  · intro x hx
    exact (H.tested μ hx.1 L).1.sub (hi x)
  · intro u _
    simpa only [sub_self] using (H.trace u g hg hd).sub_const (observe Ω g (A u))
  · intro u _ x hx
    exact ((H.orbit u).diff x hx.1 g hg hd).sub_const (L (A u))
  · intro u hu x hx
    exact ((D x).le_opNorm _).trans (mul_le_mul
      (hB x ⟨(hu.1.trans hx.1).le,hx.2.le⟩) (hb u hu x ⟨hx.1,hx.2.le⟩)
      (norm_nonneg _) hB₀)
  · filter_upwards [lt_mem_nhds ht] with x hx
    exact he x hx

end Family
end Finn.AnnulusBuild
