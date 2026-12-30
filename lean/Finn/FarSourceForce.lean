-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceSystem
public import Finn.TestedSpace
public import Finn.LinearApply

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! The two regions of the whole-plane stress use the original Z norm
with constant one. The cutoff erases all values inside the body. -/

variable {K Ω : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
  {s t : ℝ} {ζ : Scalar}

theorem zero_off (hz : Mask ζ) (ho : outside ⊆ Ω) {y : Plane} (hy : y ∉ Ω) :
    ζ y = 0 :=
  hz.inner _ ((le_of_not_gt fun h => hy (ho h)).trans (by norm_num))

theorem stress_le (K : Set Plane) (hs : s ∈ P.I) :
    sizeZ (exterior K P.a) (P.F s) ≤ P.Z K :=
  le_biSup (fun r => sizeZ (exterior K P.a) (P.F r)) hs

theorem tensor_le (hK : Body K) (hp : P.Solution K T E) (hs : s ∈ P.I) :
    tensorNorm annulus (P.F s) 3 ≤ P.Z K :=
  (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume
    (LinearApply.annulus_subset_near hK hp.1))).trans (le_self_add.trans (stress_le K hs))

theorem time_measurable (ha : P.Admissible) : MeasurableSet P.I := by
  rcases ha.1 with h | ⟨b,h⟩
  · rw [h]; exact MeasurableSet.univ
  · rw [h]; exact measurableSet_Iio

theorem stress_slices (hK : Body K) (hp : P.Solution K T E) :
    ∀ᵐ s : ℝ, s ∈ P.I → AEStronglyMeasurable (P.F s) (dx annulus) ∧
      MemLp (fun y => matrixSize (P.F s y)) 3 (dx annulus) := by
  have : SFinite (dx (exterior K P.a)) := by unfold dx; infer_instance
  rw [← ae_restrict_iff' (time_measurable hp.2.2.1)]
  filter_upwards [ae_restrict_mem (time_measurable hp.2.2.1),
    hp.2.2.2.2.1.prodMk_left] with s hs hm
  have hsub : annulus ⊆ exterior K P.a := fun _ hy => outside_exterior hK hp.1 hy.1
  exact ⟨hm.mono_measure (Measure.restrict_mono_set volume hsub),
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((tensor_le hK hp hs).trans_lt hp.2.2.2.2.2.2.2.1)⟩

theorem masked_near (hz : Mask ζ) (hK : Body K) (hp : P.Solution K T E) (hs : s ∈ P.I) :
    tensorNorm (disk 2) (cutForce ζ P.F s) 3 ≤ P.Z K := by
  let Ω := exterior K P.a
  let f := fun y => matrixSize (P.F s y)
  have hnear : eLpNorm f 3 (dx (near Ω)) ≤ P.Z K := le_self_add.trans (stress_le K hs)
  have hf := aestronglyMeasurable_of_eLpNorm_lt_top
    (hnear.trans_lt hp.2.2.2.2.2.2.2.1)
  have he : MeasurableSet (disk 2) := (isOpen_lt continuous_radius continuous_const).measurableSet
  have hn : MeasurableSet (near Ω) := (Tested.measurable_exterior hK _).inter he
  have hu : AEStronglyMeasurable ((near Ω).indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hn).mpr hf
  have eq : (disk 2).indicator (fun y => matrixSize (cutForce ζ P.F s y)) =
      ζ * (near Ω).indicator f := by
    ext y
    by_cases hy : y ∈ disk 2
    · rw [indicator_of_mem hy, cutForce, LinearApply.matrixSize_smul _ (hz.range y).1,
        Pi.mul_apply]
      by_cases ho : y ∈ Ω
      · rw [indicator_of_mem (show y ∈ near Ω from ⟨ho,hy⟩)]
      · rw [zero_off hz (outside_exterior hK hp.1) ho, zero_mul, zero_mul]
    · have hno : y ∉ near Ω := fun h => hy h.2
      simp [indicator_of_notMem hy, indicator_of_notMem hno]
  unfold tensorNorm dx
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict he.nullMeasurableSet, eq]
  refine (eLpNorm_mono (hz.smooth.continuous.aestronglyMeasurable.mul hu)
    (g := (near Ω).indicator f) ?_).trans ?_
  · intro y
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hz.range y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hz.range y).2
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hn.nullMeasurableSet]
    exact hnear

theorem masked_far (hz : Mask ζ) (K : Set Plane) (hs : s ∈ P.I) :
    ∀ᵐ y ∂dx far, ENNReal.ofReal (matrixSize (cutForce ζ P.F s y)) ≤
      P.Z K * ENNReal.ofReal ((wake y ^ 2)⁻¹) := by
  let f := fun y => wake y ^ 2 * matrixSize (P.F s y)
  have hb : eLpNormEssSup f (dx far) ≤ P.Z K :=
    eLpNormEssSup_le_eLpNorm_top.trans (le_add_self.trans (stress_le K hs))
  have hm : MeasurableSet far := measurableSet_le measurable_const continuous_radius.measurable
  filter_upwards [ae_restrict_mem hm, eNorm_ae_le_eLpNormEssSup f (dx far)] with y hy h
  have hw : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hy)
  have hn : 0 ≤ matrixSize (P.F s y) := Real.sqrt_nonneg _
  have he : matrixSize (cutForce ζ P.F s y) = f y * ((wake y ^ 2)⁻¹) := by
    rw [cutForce, hz.outer y ((by norm_num : (11/8:ℝ) ≤ 2).trans hy), one_smul]
    dsimp [f]
    rw [mul_comm (wake y ^ 2), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hf : 0 ≤ f y := mul_nonneg (sq_nonneg _) hn
  rw [he, ENNReal.ofReal_mul hf, ← Real.eNorm_of_nonneg hf]
  exact mul_le_mul_left (h.trans hb) _

end Finn.FarSource
