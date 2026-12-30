-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StreamBuild

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Finn.StreamBuild
open FarSource Vorticity

/-- Insert an independent endpoint and integrate in the last coordinate.
The two indicators give the signed integral even for negative endpoints. -/
private theorem joint_interval {X : Type} [MeasurableSpace X] {ν : Measure X}
    {g : X × ℝ → ℝ} (hg : AEStronglyMeasurable g (ν.prod volume)) :
    AEStronglyMeasurable (fun p : X × ℝ => ∫ x in (0 : ℝ)..p.2, g (p.1, x))
      (ν.prod volume) := by
  have h : AEStronglyMeasurable (fun w : (X × ℝ) × ℝ => g (w.1.1, w.2))
      ((ν.prod volume).prod volume) :=
    hg.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id volume))
  have hp : MeasurableSet {w : (X × ℝ) × ℝ | w.2 ∈ Ioc 0 w.1.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
  have hn : MeasurableSet {w : (X × ℝ) × ℝ | w.2 ∈ Ioc w.1.2 0} :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  refine ((h.indicator hp).integral_prod_right'.sub
    (h.indicator hn).integral_prod_right').congr ?_
  filter_upwards with p
  change (∫ x, (Ioc 0 p.2).indicator (fun x => g (p.1, x)) x) -
    (∫ x, (Ioc p.2 0).indicator (fun x => g (p.1, x)) x) = _
  rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
  rfl

/-- In the order ((time, y), x), the horizontal primitive and both
weighted averages integrate in the last coordinate. -/
private theorem joint_stream {ρ : ℝ → ℝ} (hρ : Weight ρ) {I : Set ℝ} {u : Flow}
    (hu : Joint I u) : Joint I (fun s => stream ρ (u s)) := by
  let ν := volume.restrict I
  have swap : MeasurePreserving (fun z : ST => (z.1, z.2.swap))
      (ν.prod volume) (ν.prod volume) :=
    (MeasurePreserving.id ν).prod Measure.measurePreserving_swap
  have assoc := measurePreserving_prodAssoc ν (volume : Measure ℝ) (volume : Measure ℝ)
  have h : AEStronglyMeasurable (fun w : Plane × ℝ => u w.1.1 (w.2, w.1.2))
      ((ν.prod volume).prod volume) :=
    (hu.comp_measurePreserving swap).comp_measurePreserving assoc
  have hc (i : Fin 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp_aestronglyMeasurable h
  have hw : AEStronglyMeasurable (fun w : Plane × ℝ => ρ w.2)
      ((ν.prod volume).prod volume) :=
    (hρ.smooth.continuous.comp continuous_snd).aestronglyMeasurable
  have hp := joint_interval (hc 1)
  have ha := (hw.mul hp).integral_prod_right'
  have hv := joint_interval (hw.mul (hc 0)).integral_prod_right'
  exact (((hp.sub ha.comp_fst).sub hv.comp_fst).comp_measurePreserving
    (assoc.symm _)).comp_measurePreserving swap

/-- Subtract the annular mean at each time. -/
private theorem joint_normalize {I : Set ℝ} {f : ℝ → Scalar} (hf : Joint I f) :
    Joint I (fun s => normalize (f s)) := by
  have : SFinite (dx annulus) := by unfold dx; infer_instance
  have hr : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict I).prod (dx annulus)) :=
    hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hm : AEStronglyMeasurable (fun s => ⨍ x, f s x ∂dx annulus) (volume.restrict I) := by
    simp_rw [MeasureTheory.average_eq]
    exact hr.integral_prod_right'.const_smul ((dx annulus).real univ)⁻¹
  exact hf.sub hm.comp_fst

/-- The normalized stream of a jointly measurable flow is jointly measurable.
The proof works directly with restricted time measure for any set of times. -/
theorem joint (ρ : ℝ → ℝ) (hρ : Weight ρ) (I : Set ℝ) (hI : MeasurableSet I)
    (u : Flow) (hu : FarSource.Joint I u) :
    FarSource.Joint I (fun s => normalize (stream ρ (u s))) := by
  have _ := hI
  exact joint_normalize (joint_stream hρ hu)

end Finn.StreamBuild
