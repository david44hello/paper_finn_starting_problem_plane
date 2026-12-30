-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RingDivPolar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RingDiv

open Vorticity FarSource
variable {f : Scalar} {q : ℝ≥0∞}

/-- The polar load includes one factor of the radius, bounded by two.
The inverse coordinate change has norm at most one in the other direction. -/
theorem load_bound (hf : MemLp f q volume) :
    eLpNorm (load f) q μ ≤ 2 * eLpNorm f q volume := by
  have hm := hf.aestronglyMeasurable.mono_measure
    (lower.trans (show dx annulus ≤ volume from Measure.restrict_le_self))
  have h := hm.comp_aemeasurable outwards.1
  have hL : AEStronglyMeasurable (load f) μ := measurable_fst.aestronglyMeasurable.mul h
  refine le_trans (b := eLpNorm ((2:ℝ) • (f ∘ polarCoord.symm)) q μ)
    (eLpNorm_mono_ae hL ?_) ?_
  · filter_upwards [good_point] with p hp
    have hpos := zero_lt_one.trans hp.1.1
    simp only [Pi.smul_apply,load,Function.comp_apply,norm_mul,norm_smul,
      Real.norm_of_nonneg hpos.le,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (hp.1.2.le.trans (by norm_num : (3/2:ℝ) ≤ 2)) (norm_nonneg _)
  · rw [eLpNorm_const_smul,Real.eNorm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_ofNat,← eLpNorm_map_measure hm outwards.1]
    exact mul_le_mul_right (eLpNorm_mono_measure _ (lower.trans Measure.restrict_le_self)) _

theorem load_mem (hq : 0 < q) (hf : MemLp f q volume) : MemLp (load f) q μ :=
  (memLp_iff_eLpNorm_of_pos hq).mpr ((load_bound hf).trans_lt
    (ENNReal.mul_lt_top (by finiteness) hf.eLpNorm_lt_top))

theorem load_integral (hs : tsupport f ⊆ annulus) :
    (∫ p, load f p ∂μ) = ∫ y, f y := by
  refine (integrate f).symm.trans ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)))

theorem solve_bound (hv : MemLp (vector (load f)) q μ) :
    eLpNorm (solve f) q volume ≤ (2:ℝ≥0∞) ^ (1/q).toReal * eLpNorm (vector (load f)) q μ := by
  have hm := hv.aestronglyMeasurable.mono_ac inwards.2
  rw [solve,eLpNorm_indicator_eq_eLpNorm_restrict
    (annulus_set.inter polarCoord.open_source.measurableSet).nullMeasurableSet]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ inter_subset_left)).trans ?_
  change eLpNorm (vector (load f) ∘ polarCoord) q (dx annulus) ≤ _
  rw [← eLpNorm_map_measure hm inwards.1]
  exact (eLpNorm_mono_measure _ upper).trans (eLpNorm_smul_measure_le _ _ _ _)

theorem estimate (hq : 0 < q) (hrect : RectangleEstimate q) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ f : Scalar, MemLp f q volume →
      MemLp (solve f) q volume ∧ eLpNorm (solve f) q volume ≤ A * eLpNorm f q volume := by
  obtain ⟨C,hC,h⟩ := hrect
  let A := (2 : ℝ≥0∞) ^ (1/q).toReal * C * 2
  have hA : A < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (by norm_num)) hC) (by finiteness)
  refine ⟨A,hA,fun f hf => ?_⟩
  obtain ⟨hv,hb⟩ := h _ (load_mem hq hf)
  have he : eLpNorm (solve f) q volume ≤ A * eLpNorm f q volume :=
    (solve_bound hv).trans ((mul_le_mul_right (hb.trans (mul_le_mul_right (load_bound hf) _))
      _).trans_eq (by unfold A; ac_rfl))
  exact ⟨(memLp_iff_eLpNorm_of_pos hq).mpr (he.trans_lt
    (ENNReal.mul_lt_top hA hf.eLpNorm_lt_top)),he⟩

end Finn.RingDiv
