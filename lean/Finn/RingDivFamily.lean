-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RingDivPolar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RingDiv
open Vorticity

/-! Joint measurability of the two primitives in the annular divergence
solver. All product measures are restricted to the coordinates in use.
In particular the input need only be measurable up to a product null set. -/

/-- Insert an extra copy of the interval for the upper endpoint. The
projection forgetting it preserves null sets under inverse image. -/
private theorem joint_primitive {X : Type} [MeasurableSpace X] {ν : Measure X}
    {a b : ℝ} {g : X × ℝ → ℝ}
    (hg : AEStronglyMeasurable g (ν.prod (volume.restrict (Ioo a b)))) :
    AEStronglyMeasurable (fun z : X × ℝ => ∫ s in Ioo a z.2, g (z.1, s))
      (ν.prod (volume.restrict (Ioo a b))) := by
  let ρ := volume.restrict (Ioo a b)
  have h : AEStronglyMeasurable (fun w : (X × ℝ) × ℝ => g (w.1.1, w.2))
      ((ν.prod ρ).prod ρ) :=
    hg.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id ρ))
  have hs : MeasurableSet {w : (X × ℝ) × ℝ | w.2 ∈ Ioo a w.1.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd)
  refine (h.indicator hs).integral_prod_right'.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b)))] with z hz
  change (∫ s, (Ioo a z.2).indicator (fun s => g (z.1, s)) s ∂ρ) = _
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset
    (Ioo_subset_Ioo_right hz.2.le)]

private theorem continuous_pair {f g : ST → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => (!₂[f z, g z] : Vec)) := by
  change Continuous (WithLp.toLp 2 ∘ fun z => ![f z, g z])
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg

/-- Joint measurability of the rectangular field for the original
representative, with no integrability hypothesis on individual slices. -/
theorem joint_vector {I : Set ℝ} {F : ℝ → Scalar}
    (hF : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict I).prod μ)) :
    AEStronglyMeasurable (Function.uncurry (fun t => vector (F t)))
      ((volume.restrict I).prod μ) := by
  have hp := measurePreserving_prodAssoc (volume.restrict I)
    (volume.restrict radii) (volume.restrict angles)
  have h : AEStronglyMeasurable (fun z : Plane × ℝ => F z.1.1 (z.1.2, z.2))
      (((volume.restrict I).prod (volume.restrict radii)).prod (volume.restrict angles)) :=
    hF.comp_measurePreserving hp
  have hm : AEStronglyMeasurable (fun z : Plane => avg (F z.1) z.2)
      ((volume.restrict I).prod (volume.restrict radii)) :=
    aestronglyMeasurable_const.mul h.integral_prod_right'
  have hr : AEStronglyMeasurable (fun z : ST => radial (F z.1) z.2.1)
      ((volume.restrict I).prod μ) :=
    (joint_primitive hm).comp_fst.comp_measurePreserving (hp.symm _)
  have ha : AEStronglyMeasurable (fun z : ST => angular (F z.1) z.2)
      ((volume.restrict I).prod μ) :=
    (joint_primitive (h.sub hm.comp_fst)).comp_measurePreserving (hp.symm _)
  have hc := Real.continuous_cos.comp (continuous_snd.snd : Continuous fun z : ST => z.2.2)
  have hs := Real.continuous_sin.comp (continuous_snd.snd : Continuous fun z : ST => z.2.2)
  exact ((hr.div₀ continuous_snd.fst.aestronglyMeasurable).smul
    (continuous_pair hc hs).aestronglyMeasurable).add
      (ha.smul (continuous_pair hs.neg hc).aestronglyMeasurable)

/-- Transport the family through the two polar maps, then extend the
result by zero outside the part of the annulus in the polar chart. -/
theorem joint_solve_of_quasiMeasurePreserving
    (hp : QuasiMeasurePreserving polarCoord (dx annulus) μ)
    (hi : QuasiMeasurePreserving polarCoord.symm μ (dx annulus)) :
    ∀ I : Set ℝ, MeasurableSet I → ∀ f : ℝ → Scalar, FarSource.Joint I f →
      FarSource.Joint I (fun t => solve (f t)) := by
  intro I _ f hf
  have : SFinite (dx annulus) := by unfold dx; infer_instance
  have ht := QuasiMeasurePreserving.id (volume.restrict I)
  have hf' : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict I).prod (dx annulus)) :=
    hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hl : AEStronglyMeasurable (Function.uncurry (fun t => load (f t)))
      ((volume.restrict I).prod μ) :=
    continuous_snd.fst.aestronglyMeasurable.mul
      (hf'.comp_quasiMeasurePreserving (ht.prodMap hi))
  have hv := (joint_vector hl).comp_quasiMeasurePreserving (ht.prodMap hp)
  exact FarSource.joint_extend
    (f := fun t x => vector (load (f t)) (polarCoord x))
    (annulus_set.inter polarCoord.open_source.measurableSet)
    (hv.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono_set volume inter_subset_left)))

/-- The annular divergence solver acts on jointly measurable families. -/
theorem joint_solve :
    ∀ I : Set ℝ, MeasurableSet I → ∀ f : ℝ → Scalar, FarSource.Joint I f →
      FarSource.Joint I (fun t => solve (f t)) :=
  joint_solve_of_quasiMeasurePreserving inwards outwards

end Finn.RingDiv
