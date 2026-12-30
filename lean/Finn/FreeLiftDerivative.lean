-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FreeLiftSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.FreeLift

open Finn.Weak Finn.Tested

open Finn.Adjoint

/-! Differentiate the double spatial integral at positive lag. On a compact
time neighborhood strictly below t the differentiated kernel is bounded on
the product of the two compact supports. Fubini then reduces the result to
the spatial integration by parts. -/

variable {E g : Field} {h : ℝ → ℝ} {t r : ℝ}

private def weighted (K : Plane → Plane → ℝ) (g E : Field) (p : Plane × Plane) : ℝ :=
  K p.1 p.2 * inner ℝ (g p.1) (E p.2)

private theorem vanishes (K : Plane → Plane → ℝ) {p : Plane × Plane}
    (hp : p ∉ tsupport g ×ˢ tsupport E) : weighted K g E p = 0 := by
  by_cases hz : p.1 ∈ tsupport g
  · have hy : p.2 ∉ tsupport E := fun hy => hp ⟨hz,hy⟩
    simp [weighted, image_eq_zero_of_notMem_tsupport hy]
  · simp [weighted, image_eq_zero_of_notMem_tsupport hz]

private theorem integrable_weighted {K : Plane → Plane → ℝ}
    (hc : Continuous (Function.uncurry K)) (hg : test g) (he : SmoothTest univ E) :
    Integrable (weighted K g E) (volume.prod volume) := by
  have hcont : Continuous (weighted K g E) :=
    hc.mul ((hg.1.1.continuous.comp continuous_fst).inner (he.1.continuous.comp continuous_snd))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (IsCompact.prod hg.1.2.1 he.2.1) ?_)
  intro p hp
  exact by_contra fun h' => hp (vanishes K h')

private theorem int_kernel (hg : test g) (he : SmoothTest univ E) (τ d : ℝ) :
    Integrable (weighted (kernel τ d) g E) (volume.prod volume) :=
  integrable_weighted ((continuous_heatDensity τ).comp
    ((continuous_snd.add continuous_const).sub continuous_fst)) hg he

/-- Write the original pairing as a single integral on the product plane. -/
private theorem as_integral (hg : test g) (he : SmoothTest univ E) (h : Speed) (hrt : r < t) :
    dot E (freeAdjoint h t (t-r) g) =
      ∫ p, weighted (kernel (t-r) (displacement h t r)) g E p ∂volume.prod volume := by
  rw [integral_prod_symm _ (int_kernel hg he _ _)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  let x : Plane := y + (displacement h t r,0)
  have heq : freeAdjoint h t (t-r) g y = ∫ z, heatDensity (t-r) (x-z) • g z := by
    rw [freeAdjoint, ite_eq_right (sub_pos.mpr hrt).ne', sub_sub_cancel]
    rfl
  dsimp only
  rw [heq, ← integral_inner (integrable_heat_smul hg.1.1.continuous hg.1.2.1 _ x)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [real_inner_smul_right, real_inner_comm]
  rfl

private theorem rate_on (hh : Continuous h) (t : ℝ) :
    ContinuousOn (fun p : ℝ × (Plane × Plane) => rate h t p.1 p.2.1 p.2.2)
      (Iio t ×ˢ univ) := by
  have hd := continuous_displacement hh t
  have hq : ∀ y : Plane, radius y ^ 2 = y.1 ^ 2 + y.2 ^ 2 :=
    fun _ => Real.sq_sqrt (by positivity)
  simp only [rate, kernel, heatDensity, hq]
  intro p hp
  have hpos : 0 < t - p.1 := sub_pos.mpr hp.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

private theorem slice {G : ℝ → Plane × Plane → ℝ}
    (hcont : ContinuousOn (Function.uncurry G) (Iio t ×ˢ univ)) (hrt : r < t) :
    Continuous (G r) := by
  have hpair : Continuous (fun p : Plane × Plane => (r,p)) :=
    continuous_const.prodMk continuous_id
  have hm : MapsTo (fun p : Plane × Plane => (r,p)) univ (Iio t ×ˢ univ) :=
    fun _ _ => ⟨hrt, mem_univ _⟩
  have hs := hcont.comp hpair.continuousOn hm
  exact continuousOn_univ.mp hs

private theorem deriv_integral (hg : test g) (he : SmoothTest univ E)
    (hh : Continuous h) (hrt : r < t) :
    let F := fun u => weighted (kernel (t-u) (displacement h t u)) g E
    let G := fun u => weighted (rate h t u) g E
    Integrable (G r) (volume.prod volume) ∧
      HasDerivAt (fun u => ∫ p, F u p ∂volume.prod volume)
        (∫ p, G r p ∂volume.prod volume) r := by
  intro F G
  obtain ⟨I,hI,hr,hIt⟩ := exists_compact_subset isOpen_Iio (show r ∈ Iio t from hrt)
  let S := tsupport g ×ˢ tsupport E
  have hS : IsCompact S := IsCompact.prod hg.1.2.1 he.2.1
  have hcont : ContinuousOn (Function.uncurry G) (Iio t ×ˢ univ) :=
    (rate_on hh t).mul (((hg.1.1.continuous.comp (continuous_fst.comp continuous_snd)).inner
      (he.1.continuous.comp (continuous_snd.comp continuous_snd))).continuousOn)
  have hmeas := slice hcont hrt
  obtain ⟨C,hC⟩ := (hI.prod hS).exists_bound_of_continuousOn (hcont.mono
    (prod_mono hIt (subset_univ S)))
  have hi : Integrable (S.indicator (fun _ => C)) (volume.prod volume) :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (mem_interior_iff_mem_nhds.mp hr)
    (Eventually.of_forall fun u => (int_kernel hg he (t-u) (displacement h t u)).aestronglyMeasurable)
    (int_kernel hg he (t-r) (displacement h t r)) hmeas.aestronglyMeasurable ?_ hi ?_
  · refine ae_of_all _ fun p u hu => ?_
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      exact hC (u,p) ⟨hu,hp⟩
    · rw [indicator_of_notMem hp, show G u p = 0 from vanishes _ hp, norm_zero]
  · exact ae_of_all _ fun p u hu => (deriv_kernel hh (show u < t from hIt hu) p.1 p.2).mul_const
      (inner ℝ (g p.1) (E p.2))

/-- The classical interior differential identity for the actual free adjoint. -/
theorem pairing_deriv (hE : Lift E) (hh : Continuous h) (hg : test g) (hrt : r < t) :
    HasDerivAt (fun u => dot E (freeAdjoint h t (t-u) g))
      (dot (h r • Dx 0 E - lap E) (freeAdjoint h t (t-r) g)) r := by
  have he : SmoothTest univ E := ⟨hE.1, hE.2.1, subset_univ _⟩
  obtain ⟨hi,hd⟩ := deriv_integral hg he hh hrt
  have hb := smooth_rhs hE (h r)
  rw [as_integral hg hb h hrt, integral_prod _ (int_kernel hg hb _ _)]
  rw [integral_prod _ hi] at hd
  have heq (z : Plane) :
      (∫ y, weighted (rate h t r) g E (z,y)) =
        ∫ y, weighted (kernel (t-r) (displacement h t r)) g (h r • Dx 0 E - lap E) (z,y) :=
    spatial_pairing hE h hrt z (g z)
  simp_rw [heq] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hrt] with u hu
  exact as_integral hg he h hu

end Finn.FreeLift
