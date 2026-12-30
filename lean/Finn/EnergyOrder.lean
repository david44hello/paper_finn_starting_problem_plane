-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyInitial
public import Finn.Extension
public import Finn.HardyLp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.EnergyOrder

open Vorticity KernelSpace Extension

/-! Use a finite-time vector formula in the natural order of its
quantifiers. Both sides are measurable in the completed product, so the
space and time null sets can be interchanged. -/

variable {K : Set Plane} {P : EnergyData} {L : HeatKernel} {q : Pieces}
  {h : Speed} {u : Field} {f : Stress}

theorem potential_meas (hh : Start h) (hL : Measurable (Function.uncurry L))
    (hf : AEStronglyMeasurable (Function.uncurry f) volume) :
    Measurable (Function.uncurry (potential h L f)) := by
  let g := Function.curry (hf.mk (Function.uncurry f))
  have he : Function.uncurry f =ᵐ[volume] Function.uncurry g := hf.ae_eq_mk
  rw [HardyLp.potential_congr_ae he]
  exact measurable_potential hh hL hf.stronglyMeasurable_mk.measurable

theorem continuous_propagated (hh : Start h) (hu : MemLp u 2 volume) (T : ℝ) :
    ContinuousOn (Function.uncurry (propagated h u)) (Ioo 0 T ×ˢ far) := by
  have hH : Continuous (ShiftDrift.primitive (ShiftDrift.extendOne h)) :=
    intervalIntegral.continuous_primitive
      (ShiftDrift.intervalIntegrable (ShiftDrift.extendOne_measurable hh.1.measurable)
        (ShiftDrift.extendOne_range hh)) 0
  have hc : Continuous (fun p : ℝ × Plane =>
      (p.1, p.2 - (ShiftDrift.primitive (ShiftDrift.extendOne h) p.1, 0))) :=
    continuous_fst.prodMk (continuous_snd.sub ((hH.comp continuous_fst).prodMk continuous_const))
  intro p hp
  exact ((continuousAt_heat hu hp.1.1 _).comp (x := p) hc.continuousAt).continuousWithinAt

abbrev cylinder (P : EnergyData) := (volume.restrict (Ioo 0 P.T)).prod (dx far)

theorem v₂_meas (hK : Body K) (hp : P.Valid K) (hL : Measurable (Function.uncurry L))
    (hz : Measurable q.ζ) (hu : MemLp q.initial 2 volume) :
    AEStronglyMeasurable (Function.uncurry (q.V₂ K L P)) (cylinder P) := by
  have hf := forward_measurable (Tested.measurable_exterior hK _) hz hp.2.2.2.2.1
  have hm : AEStronglyMeasurable (Function.uncurry (propagated P.h q.initial)) (cylinder P) := by
    rw [cylinder, dx, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (continuous_propagated hp.2.1 hu P.T).aestronglyMeasurable
      (measurableSet_Ioo.prod Biot.far_meas)
  exact hm.add (potential_meas hp.2.1 hL hf).aestronglyMeasurable

def SplitAt (K : Set Plane) (L : HeatKernel) (P : EnergyData) (q : Pieces) (t : ℝ) (y : Plane) :=
  P.z t y = q.V₀ t y + (q.V₁ t y + q.V₂ K L P t y)

theorem reverse (hK : Body K) (hp : P.Valid K) (hL : Measurable (Function.uncurry L))
    (hz : Measurable q.ζ) (hu : MemLp q.initial 2 volume)
    (h₀ : Measurable (Function.uncurry q.V₀)) (h₁ : Measurable (Function.uncurry q.V₁))
    (hs : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ∀ᵐ y ∂dx far, SplitAt K L P q t y) :
    ∀ᵐ y ∂dx far, ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), SplitAt K L P q t y := by
  have : SFinite (dx far) := by unfold dx; infer_instance
  have : SFinite (dx (exterior K P.a)) := by unfold dx; infer_instance
  let f := fun p : ℝ × Plane => P.z p.1 p.2 -
    (q.V₀ p.1 p.2 + (q.V₁ p.1 p.2 + q.V₂ K L P p.1 p.2))
  have hm : AEStronglyMeasurable f (cylinder P) :=
    (hp.2.2.2.2.2.1.1.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono_set volume (Far.far_subset_exterior hK hp.1)))).sub
      (h₀.aestronglyMeasurable.add (h₁.aestronglyMeasurable.add (v₂_meas hK hp hL hz hu)))
  have hi : (∫⁻ p, ‖f p‖ₑ ∂cylinder P) = 0 := by
    rw [cylinder, lintegral_prod _ hm.eNorm]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hs] with t ht
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ht] with y hy
    exact eNorm_eq_zero.mpr (sub_eq_zero.mpr hy)
  have he := (lintegral_eq_zero_iff' hm.eNorm).mp hi
  have hswap : ∀ᵐ p : Plane × ℝ ∂(dx far).prod (volume.restrict (Ioo 0 P.T)),
      ‖f p.swap‖ₑ = 0 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae he
  refine (Measure.ae_ae_of_ae_prod hswap).mono fun y hy => ?_
  filter_upwards [hy] with t ht
  exact sub_eq_zero.mp (eNorm_eq_zero.mp ht)

end Finn.EnergyOrder
