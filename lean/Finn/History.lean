-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Defect
public import Finn.Far
public import Finn.LiftSize

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Weak

open _root_.Finn.Compact

def Embedding : Prop :=
  ∀ {Ω : Set Plane}, far ⊆ Ω → ∀ v : Field, AEStronglyMeasurable v (dx Ω) →
    eLpNorm v 4 (dx Ω) ≤ 8 * sizeX Ω v

/-- Extending the translated velocity z by zero and subtracting the
global lift gives a uniform L⁴ bound on the filled velocity, for every
time of the trajectory. -/
theorem history {K : Set Plane} {T : Evolution} {E : Field}
    (hK : Body K) (hE : Lift E) (hemb : Embedding) : History K T E := by
  intro P t hd
  obtain ⟨M,hM⟩ := hd.bounded
  have he : MemLp E 4 volume := hE.1.continuous.memLp_of_hasCompactSupport hE.2.1
  let B := 8 * ENNReal.ofReal M + eLpNorm E 4 volume
  have hB : B < ⊤ := ENNReal.add_lt_top.mpr ⟨by finiteness,he.eLpNorm_lt_top⟩
  have hfin := ENNReal.add_lt_top.mpr ⟨hB,he.eLpNorm_lt_top⟩
  refine ⟨(B + eLpNorm E 4 volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n s hs
  rw [ENNReal.ofReal_toReal hfin.ne]
  have hsol := hd.solution n
  let Ω := exterior K (P n).a
  have hΩ : MeasurableSet Ω :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => (P n).a • y) by fun_prop)).measurableSet.compl
  have hu := hemb (Far.far_subset_exterior hK hsol.1) _ (Far.measurable_slice hsol hs)
  have hX : sizeX Ω ((P n).v s) ≤ ENNReal.ofReal M :=
    (le_biSup (fun s => sizeX Ω ((P n).v s)) hs).trans (hM n)
  have hv := hu.trans (mul_le_mul_right hX 8)
  have hh := drive_bounds hsol.2.2.1 s
  have hcoeff : ‖(P n).lam * (P n).h s‖ₑ ≤ 1 := by
    rw [Real.eNorm_of_nonneg (mul_nonneg hsol.2.1.1 hh.1), ENNReal.ofReal_le_one]
    exact (mul_le_of_le_one_right hsol.2.1.1 hh.2).trans hsol.2.1.2
  have hl : eLpNorm (((P n).lam * (P n).h s) • E) 4 volume ≤ eLpNorm E 4 volume := by
    rw [eLpNorm_const_smul]
    exact mul_le_of_le_one_left bot_le hcoeff
  have hz : eLpNorm (Ω.indicator ((P n).z E s)) 4 volume ≤ B := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet, Trajectory.z]
    exact (eLpNorm_add_le (by norm_num)).trans
      (add_le_add hv ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hl))
  exact ⟨hz.trans le_self_add, (eLpNorm_sub_le (by norm_num)).trans (add_le_add hz hl)⟩

end Finn.Weak
