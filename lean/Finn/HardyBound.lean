-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DriftBound
public import Finn.Potential

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

open KernelSpace

abbrev HeatKernel := ℝ → Plane → Tensor →L[ℝ] Vec

/-- The order-one derivative bound on the projected heat kernel, with the
norm of a matrix taken here as the maximum of the lengths of its columns. -/
def ProjectedKernelBound (L : HeatKernel) (C : ℝ) : Prop :=
  Measurable (Function.uncurry L) ∧
  ∀ τ > 0, ∀ z, ‖L τ z‖ ≤ C * ((radius z + Real.sqrt τ) ^ 3)⁻¹

/-- Lemma 8 in squared form for every measurable kernel dominated as in
Section 3. The full-past integral exists almost everywhere, even for
noncompact input. The constant is independent of the speed profile. -/
theorem lemma8 (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ h, Start h → ∀ L, ProjectedKernelBound L C →
    ∀ f : Stress, Measurable (Function.uncurry f) →
    (∫⁻ t, ∫⁻ y, ‖f t y‖ₑ ^ 2) < ⊤ →
      ExistsPotential h L f ∧
      (∫⁻ t, ∫⁻ y, (ENNReal.ofReal ((wake y)⁻¹) * ‖potential h L f t y‖ₑ) ^ 2) ≤
        ENNReal.ofReal B * ∫⁻ t, ∫⁻ y, ‖f t y‖ₑ ^ 2 := by
  obtain ⟨B, hB, hbound⟩ := drift_bound C hC
  refine ⟨B, hB, ?_⟩
  intro h hh L hL f hf hfin
  let K := fun τ y => ‖L τ y‖
  let F := fun t y => ‖f t y‖ₑ
  have hK : ∀ τ > 0, ∀ z, ‖K τ z‖ ≤ C * ((radius z + Real.sqrt τ) ^ 3)⁻¹ := by
    simpa only [K, norm_norm] using hL.2
  have hm : Measurable (Function.uncurry (weighted h K F)) :=
    measurable_weighted (K := K) (F := F) hh hL.1.norm hf.eNorm
  have hW := hbound h hh K hK F hf.eNorm hfin (weighted h K F) hm (fun _ _ => le_rfl)
  refine ⟨existsPotential_of_weighted_lt_top hh hL.1 hf
    (hW.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)), ?_⟩
  exact le_trans (lintegral_mono fun t => lintegral_mono fun y =>
    pow_le_pow_left (potential_le_weighted h L f t y) 2) hW

end Finn
