-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestEnergy

open Carrier

variable {Ω : Set Plane} {E : Field} {h : Speed} {u v : Flow}

/-- Use the zero extension to have measurable slices on the whole plane
when applying the pointwise product estimate. -/
def field (x : X Ω) : Flow := fun t => Ω.indicator (rep x t)

theorem field_ae (ho : MeasurableSet Ω) (x : X Ω) (t : ℝ) :
    field x t =ᵐ[dx Ω] rep x t := by
  filter_upwards [ae_restrict_mem (μ := volume) ho] with y hy
  exact indicator_of_mem hy _

theorem field_meas (ho : MeasurableSet Ω) (x : X Ω) (t : ℝ) :
    AEStronglyMeasurable (field x t) volume :=
  (aestronglyMeasurable_indicator_iff ho).mpr ((rep_mem x).slice t)

theorem field_size (hf : far ⊆ Ω) (ho : MeasurableSet Ω) (x : X Ω) :
    flowSize Ω (field x) = ENNReal.ofReal ‖x‖ :=
  (flow_congr hf (field_ae ho x)).trans (norm_eq x)

theorem field_mem (hf : far ⊆ Ω) (ho : MeasurableSet Ω) (x : X Ω) :
    Carrier.Mem Ω (field x) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  refine ⟨(rep_mem x).joint.congr ?_,fun t => (field_meas ho x t).restrict, ?_,
    (field_size hf ho x).trans_lt ENNReal.ofReal_lt_top⟩
  · have ha : ∀ᵐ p : ℝ × Plane ∂volume.prod (dx Ω), p.2 ∈ Ω :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem ho)
    filter_upwards [ha] with p hp
    exact (indicator_of_mem hp (rep x p.1)).symm
  · intro t ht
    rw [field, (rep_mem x).rest t ht, indicator_zero']

theorem sub_size (hf : far ⊆ Ω) {x y : X Ω} (hu : ∀ t, u t =ᵐ[dx Ω] rep x t)
    (hv : ∀ t, v t =ᵐ[dx Ω] rep y t) :
    flowSize Ω (u-v) = ENNReal.ofReal (dist x y) :=
  (flow_congr hf (u := u-v) (v := rep x - rep y) fun t => (hu t).sub (hv t)).trans
    (Carrier.dist_eq x y)

theorem force_delta (hf : far ⊆ Ω) (ho : MeasurableSet Ω) (x y : X Ω) :
    forceSize Ω (force (field x) - force (field y)) ≤
      (ENNReal.ofReal ‖x‖ + ENNReal.ofReal ‖y‖) * ENNReal.ofReal (dist x y) := by
  rw [← field_size hf ho x, ← field_size hf ho y,
    ← sub_size hf (field_ae ho x) (field_ae ho y)]
  refine iSup_le fun t => (Rigidity.sizeZ_difference_le Ω (field_meas ho x t)
    (field_meas ho y t)).trans ?_
  exact mul_le_mul' (add_le_add (Rigidity.sizeX_le_flowSize _ _ t)
    (Rigidity.sizeX_le_flowSize _ _ t)) (Rigidity.sizeX_le_flowSize Ω (field x - field y) t)

theorem force_zero (hf : far ⊆ Ω) (ho : MeasurableSet Ω) :
    forceSize Ω (force (field (0 : X Ω))) = 0 := by
  let w := field (0 : X Ω)
  have hz : flowSize Ω w = 0 := by rw [field_size hf ho, norm_zero, ENNReal.ofReal_zero]
  apply nonpos_iff_eq_zero.mp
  refine iSup_le fun t => ?_
  have hneg (D : Force) : sizeZ Ω (-D) = sizeZ Ω D := by simp [sizeZ, matrixSize]
  change sizeZ Ω (-tensor (w t) (w t)) ≤ _
  rw [hneg]
  have ht := (Rigidity.sizeX_le_flowSize _ w t).trans hz.le
  exact (product_estimate _ _ _).trans ((mul_le_mul' ht ht).trans_eq (zero_mul _))

/-- Applying Fubini to completed-measurable versions is important here.
An arbitrary map defined separately off a null set on each slice need
not be measurable on the product. -/
theorem joint_ae (hu : AEStronglyMeasurable (Function.uncurry u) (volume.prod (dx Ω)))
    (hv : AEStronglyMeasurable (Function.uncurry v) (volume.prod (dx Ω)))
    (he : ∀ t, u t =ᵐ[dx Ω] v t) :
    Function.uncurry u =ᵐ[volume.prod (dx Ω)] Function.uncurry v := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hm := (hu.sub hv).eNorm
  have hz : (∫⁻ p, ‖(Function.uncurry u - Function.uncurry v) p‖ₑ
      ∂volume.prod (dx Ω)) = 0 := by
    rw [lintegral_prod _ hm]
    apply lintegral_eq_zero_of_ae_eq_zero
    refine ae_of_all _ fun t => lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [he t] with y hy
    simp [hy]
  filter_upwards [(lintegral_eq_zero_iff' hm).mp hz] with p hp
  exact sub_eq_zero.mp (eNorm_eq_zero.mp hp)

theorem fixed_weak (hv : Linear Ω E h 1 (force u) v)
    (hu : Carrier.Mem Ω u) (he : ∀ t, v t =ᵐ[dx Ω] u t) :
    WeakSolution Ω E h 0 v := by
  refine ⟨hv.weak, EventuallyEq.of_eq (hv.rest 0 le_rfl), ?_, ?_, ?_⟩
  · intro t _
    simpa only [one_mul] using hv.sol t
  · intro k hk
    simpa only [one_mul] using hv.energy k hk
  · intro φ hφ
    have hj := joint_ae hv.joint hu.joint he
    obtain ⟨hi,hz⟩ := hv.momentum φ hφ
    have hchange : (fun p : ℝ × Plane => inner ℝ (v p.1 p.2)
        (deriv (fun t => φ t p.2) p.1 + h p.1 • Dx 0 (φ p.1) p.2 + lap (φ p.1) p.2) -
        pair (force u p.1 p.2) (grad (φ p.1) p.2)) =ᵐ[volume.prod (dx Ω)]
        (fun p => inner ℝ (v p.1 p.2)
        (deriv (fun t => φ t p.2) p.1 + h p.1 • Dx 0 (φ p.1) p.2 + lap (φ p.1) p.2) -
        pair (force v p.1 p.2) (grad (φ p.1) p.2)) := by
      filter_upwards [hj] with p hp
      change v p.1 p.2 = u p.1 p.2 at hp
      have heq : force u p.1 p.2 = force v p.1 p.2 := by
        funext i
        simp only [force, negativeProduct, Pi.neg_apply, tensor, hp]
      rw [heq]
    exact ⟨hi.congr hchange, (integral_congr_ae hchange).symm.trans hz⟩

end Finn.RestEnergy
