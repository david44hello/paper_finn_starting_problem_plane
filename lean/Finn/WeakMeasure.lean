-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Weak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.WeakMeasure

theorem mass_le_one (P : Trajectory) (hp : P.Admissible) (s t : ℝ) :
    P.h.measure.real (Ioo s t) ≤ 1 := by
  have hdiff : P.h t - P.h s ≤ 1 :=
    (sub_le_self _ (Finn.Weak.drive_bounds hp s).1).trans
      (Finn.Weak.drive_bounds hp t).2
  have hmass : P.h.measure (Ioo s t) ≤ (1 : ℝ≥0∞) := by
    calc
      P.h.measure (Ioo s t) ≤ P.h.measure (Ioc s t) :=
        measure_mono (fun _ hx => ⟨hx.1, hx.2.le⟩)
      _ = ENNReal.ofReal (P.h t - P.h s) := by
        rw [StieltjesFunction.measure_Ioc]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hdiff
      _ = 1 := ENNReal.ofReal_one
  change (P.h.measure (Ioo s t)).toReal ≤ 1
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top hmass

theorem previous_mem (P : Trajectory) (hp : P.Admissible) {t : ℝ} (ht : t ∈ P.I)
    {k : ℝ} (hk : 1 ≤ k) : t-k ∈ P.I := by
  rcases hp.1 with hI | ⟨b, hI⟩
  · rw [hI]
    exact mem_univ _
  · rw [hI] at ht ⊢
    exact mem_Iio.mpr
      (lt_of_le_of_lt (sub_le_self t (zero_le_one.trans hk)) (mem_Iio.mp ht))

end Finn.WeakMeasure
