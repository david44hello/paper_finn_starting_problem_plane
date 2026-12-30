-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildStationary
public import Finn.InitialPerturb
public import Finn.LiftMildParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! The domain hypothesis Density follows already from Testing and
weak attainability. For the Section 6 application the latter follows
from the existing existence input, without using its momentum equation. -/

variable {Ω K : Set Plane} {a : ℝ} {E : Field} {h : Speed}

/-- Every datum is a weak trace of some admissible curve. -/
def Attainable (Ω : Set Plane) : Prop :=
  ∀ f, Datum Ω f → ∃ (u : Flow) (G : Stress), Admissible Ω 1 u G ∧ u 0 =ᵐ[dx Ω] f

theorem density_of_traces (ht : Testing K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hr : Attainable (exterior K a)) : Density (exterior K a) := by
  refine density_of_annihilator ?_
  intro g hg he f hf
  obtain ⟨u,G,hu,h0⟩ := hr _ hf
  let L := fun r => pairing (exterior K a) (u r) g
  have hL : ContinuousOn L (Icc 0 1) := hu.weak _ hg
  have hx : L =ᵐ[volume.restrict (Ioo 0 1)] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu.trace] with r hmem htr
    exact stationary ht ha htr (hu.sol r (Ioo_subset_Icc_self hmem)) hg he
  have hy := Measure.eqOn_open_of_ae_eq hx isOpen_Ioo
    (hL.mono Ioo_subset_Icc_self) continuous_const.continuousOn
  have hz := hy.of_subset_closure hL continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)])
  exact (pairing_congr h0.symm Filter.EventuallyEq.rfl).trans
    (hz (left_mem_Icc.mpr zero_le_one))

private theorem energy_zero (Ω : Set Plane) (r : ℝ) : EnergyClass Ω 0 r := by
  have hz : ZeroTrace Ω 0 0 := by
    refine ⟨MemLp.zero, MemLp.zero, fun _ => 0,
      fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_, ?_⟩
    · simp
    · have hd : grad 0 = 0 := by ext; simp [grad, Dx]
      simp [hd]
  exact ⟨aestronglyMeasurable_const, by simp, 0, MemLp.zero, ae_of_all _ fun _ => hz⟩

/-- The negative lift has identically zero lifted velocity. It gives a
background for arbitrary data without first invoking a mild representation. -/
private theorem background (Ω : Set Plane) (hh : Start h) (hE : Lift E) :
    InitialPerturb.Background Ω E h (LiftMild.wall h (-1) E) := by
  have he (t : ℝ) : LiftMild.wall h (-1) E t + h t • E = 0 := by simp [LiftMild.wall]
  refine ⟨LiftMild.wall_weak hh hE, ?_, ?_, ?_⟩
  · intro t _
    rw [he]
    exact (Geometry.datum_zero Ω).2
  · intro r _
    simp_rw [he]
    exact energy_zero Ω r
  · have hm : MemLp E 4 (dx Ω) := (Tested.lift_memLp hE).restrict _
    refine lt_of_le_of_lt (iSup₂_le fun t _ => ?_) hm.eLpNorm_lt_top
    have hr := ShiftDrift.start_range hh t
    rw [LiftMild.wall, neg_one_mul, neg_smul, eLpNorm_neg, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal hr.1]
    exact mul_le_of_le_one_left bot_le (by simpa using ENNReal.ofReal_le_ofReal hr.2)

theorem attainable_of_existence (hx : InitialPerturb.Existence K)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) : Attainable (exterior K a) := by
  intro f hf
  obtain ⟨E,hE⟩ := Geometry.exists_lift
  obtain ⟨w,hw⟩ := hx a ha E hE _ Geometry.start_ramp _
    (background _ Geometry.start_ramp hE) f hf
  obtain ⟨hm,hb,G,hG,htr⟩ := hw.energy 1 zero_lt_one
  refine ⟨w,G,⟨hm,hb,hG,htr,fun r hr => hw.sol r hr.1,fun g hg => ?_⟩,hw.initial⟩
  exact (hw.weak.2 g hg).mono Icc_subset_Ici_self

theorem density_of_existence (ht : Testing K) (hx : InitialPerturb.Existence K)
    (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (1/4)) : Density (exterior K a) :=
  density_of_traces ht ha (attainable_of_existence hx ha)

end Finn.DualMild
