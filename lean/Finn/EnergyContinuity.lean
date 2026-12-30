-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StressEstimate
public import Finn.PatchGrad
public import Finn.ContinuousEnergy
public import Finn.DirContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.EnergyContinuity

open EnergyUnique

variable {Ω : Set Plane} {w : Flow} {G F : Stress}

structure Path (Ω : Set Plane) (w : Flow) (G F : Stress) : Prop where
  energy : ∀ T > 0, EnergyClass Ω w T
  initial : MemLp (w 0) 2 (dx Ω)
  gradient : ∀ T > 0, MemLp (Function.uncurry G) 2 (cylinder Ω 0 T)
  trace : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ZeroTrace Ω (w t) (G t)
  balance : ∀ T > 0, EnergyTest.Balance Ω w 0 F G T

theorem Path.traces (hp : Path Ω w G F) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (w t) (G t) :=
  ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hp.trace

theorem Path.finite (hp : Path Ω w G F) (T : ℝ) (ht : 0 ≤ T) :
    strainEnergy Ω w G T < ⊤ := by
  rcases ht.eq_or_lt with h|h
  · subst T
    simpa [strainEnergy] using ENNReal.pow_lt_top (n:=2) hp.initial.eLpNorm_lt_top
  · exact InitialEnergy.finite_strain Ω w G T (hp.energy T h) (hp.gradient T h)

/-- The right side of the energy balance is a locally integrable time
primitive. In particular the kinetic energy of the weak representative
is continuous all the way to the initial time. -/
theorem Path.kinetic_continuous (hp : Path Ω w G F) :
    ContinuousOn (fun t => (EnergyTest.kinetic Ω w t).toReal) (Ici 0) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let R := fun p : ℝ × Plane => EnergyTest.rate (w p.1 p.2) 0 (F p.1 p.2) (G p.1 p.2)
  let J := fun t => ∫ y, R (t,y) ∂dx Ω
  have hi (T : ℝ) (hT : 0 < T) : Integrable R (cylinder Ω 0 T) := (hp.balance T hT).1
  have hval (t : ℝ) (ht : 0 ≤ t) : (EnergyTest.kinetic Ω w t).toReal =
      (EnergyTest.kinetic Ω w 0).toReal + ∫ r in Ioc 0 t, J r := by
    rcases ht.eq_or_lt with ht|ht
    · subst t
      simp
    · rw [(hp.balance t ht).2, integral_Ioc_eq_integral_Ioo]
      exact congrArg ((EnergyTest.kinetic Ω w 0).toReal + ·) (integral_prod _ (hi t ht))
  intro t ht
  let b := t + 1
  have hb : 0 < b := by have : 0 ≤ t := ht; unfold b; linarith
  have hi' : IntegrableOn J (Icc (0:ℝ) b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact (hi b hb).integral_prod_left
  have hcont : ContinuousOn (fun t => (EnergyTest.kinetic Ω w t).toReal) (Icc 0 b) :=
    (continuousOn_const.add (intervalIntegral.continuousOn_primitive hi')).congr
      (fun s hs => hval s hs.1)
  have hlt : t < b := by unfold b; linarith
  exact (hcont t ⟨ht,hlt.le⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hlt)))

theorem Path.continuous (hp : Path Ω w G F) :
    ContinuousOn (fun T => (strainEnergy Ω w G T).toReal) (Ici 0) := by
  have hmax := ContinuousEnergy.continuous_max_energy _ hp.kinetic_continuous
    (fun t ht => (ENNReal.add_lt_top.mp (hp.finite t ht)).1)
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hd : ContinuousOn (fun T => (stressMass Ω G T).toReal) (Ici 0) := by
    refine DirContinuity.primitive_continuous _ ?_ (fun T hT => stressMass_lt_top (hp.gradient T hT))
    intro T hT
    exact (Disc.integrable_matrixSize_sq (hp.gradient T hT)).aestronglyMeasurable.aemeasurable.ennreal_ofReal.lintegral_prod_right'
  refine (hmax.add hd).congr ?_
  intro t ht
  have hfin := ENNReal.add_lt_top.mp (hp.finite t ht)
  exact ENNReal.toReal_add hfin.1.ne hfin.2.ne

theorem Path.ae_four (hp : Path Ω w G F) (hΩ : MeasurableSet Ω) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), MemLp (w t) 4 (dx Ω) := by
  filter_upwards [hp.trace] with t ht
  have hlt := (lady hΩ ht).trans_lt
    (ENNReal.mul_lt_top ladyConstant_lt_top
      (ENNReal.mul_lt_top ht.1.eLpNorm_lt_top ht.2.1.eLpNorm_lt_top))
  refine (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (lt_top_iff_ne_top.mpr ?_)
  intro h
  rw [h] at hlt
  norm_num at hlt

end Finn.EnergyContinuity
