-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Detection
public import Finn.ForceBound
public import Finn.HeatDecay
public import Finn.SmoothingSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Weak

open _root_.Finn.Compact

variable {K : Set Plane} {T : Evolution} {E : Field}

theorem embedding : Embedding := by
  intro Ω _ v hv
  exact (Smoothing.four_le_sizeX hv).trans (mul_le_mul_left (by norm_num : (4:ℝ≥0∞) ≤ 8) _)

theorem sourceControl (hw : Window K T) : SourceControl K T E := by
  intro P t hd g hg k hk
  obtain ⟨B,hB,h⟩ := ForceBound.uniform_force hw hg k hk
  refine ⟨B*4,by positivity, Eventually.of_forall ?_⟩
  intro n
  rw [mul_assoc]
  have hs := hd.solution n
  apply h _ _ _ (by positivity) hs.1 hs.2.2.1
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_toReal hs.2.2.2.2.2.2.2.1.ne]
  norm_num only [ENNReal.ofReal_ofNat]
  exact Smoothing.stress_ae hs (hd.times n) _

theorem pairing_bounds (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hv : VanishingBody K T) : BoundedPairings K T E :=
  boundedPairings (history hK hE embedding) (sourceControl hw) hv
    (LiftSize.source_four hE) (fun _ hg => HeatDecay.decay_free hg.1.1.continuous hg.1.2.1)

end Finn.Weak
