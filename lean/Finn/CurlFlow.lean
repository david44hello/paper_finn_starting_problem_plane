-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CurlFlowProduct

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.CurlFlow
open Vorticity FarSource Finn.Representation

/-! Whole-plane data for the scalar heat equation in Lemmas 5 and 9.
The evolution identity follows from System alone. The linear time trace
uses only compact solenoidal tests. Energy data supply the trace already. -/

variable {I : Set ℝ} {K : Set Plane} {ζ ρ : Scalar} {h : Speed} {v B : Flow}
  {F : Stress} {ψ : ℝ → Scalar} {S C : ℝ≥0∞}

/-- Subtracting the inverse curl preserves the joint measurability from
FarSource. The measurable representative is used only to apply Fubini. -/
theorem joint_biot {a : ℝ → Scalar} (ha : Joint I a) :
    Joint I (fun s => biot (a s)) := by
  let b := ha.mk (Function.uncurry a)
  have hm : Measurable (fun w : ST × Plane => b (w.1.1,w.2) • rotInv (w.1.2 - w.2)) :=
    (ha.stronglyMeasurable_mk.measurable.comp
      ((measurable_fst.fst).prodMk measurable_snd)).smul
      (Biot.measurable_rotInv.comp (measurable_fst.snd.sub measurable_snd))
  have hb : Measurable (fun x : ST => biot (fun z => b (x.1,z)) x.2) :=
    (measurable_const (a := (2 * Real.pi)⁻¹)).smul
      (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  refine hb.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod ha.ae_eq_mk)]
    with x hx
  exact congrFun (Biot.biot_congr (f := a x.1) (g := fun z => b (x.1,z)) hx).symm x.2

theorem joint (hj : JointResult I (cutVelocity ζ v ψ) (coefficients ζ ρ h v F ψ B)) :
    JointResult I (corrected ζ ρ v ψ) (coefficients ζ ρ h v F ψ B) :=
  ⟨hj.velocity.sub (joint_biot hj.error), hj.error, hj.first, hj.second, hj.force⟩

/-- The hypotheses for the whole-plane problem on the linear history.
Use equation_of_system, linear_four, linear_solenoidal, linear_uniform or
linear_trace individually when only part of this statement is needed. -/
theorem linear {T : Evolution} {E : Field} {P : Trajectory}
    (hr : LinearResult K T E P ζ ρ ψ B C) (hK : Body K) (hp : P.Solution K T E)
    (hC : C < ⊤) (ha : ∀ t, P.annulus t < ⊤) (ht : weakTrace (exterior K P.a) P.I P.v) :
    let w := corrected ζ ρ P.v ψ
    equation P.I P.h w (coefficients ζ ρ P.h P.v P.F ψ B) ∧
    (∀ s ∈ P.I, MemLp (w s) 4 volume ∧ Solenoidal univ (w s)) ∧
    (∀ t, (⨆ s ∈ P.I ∩ Iic t, eLpNorm (w s) 4 volume) < ⊤) ∧
    curlContinuous P.I w :=
  ⟨equation_of_system hr.toSystem, fun _ hs => ⟨linear_four hr hs, linear_solenoidal hr hs⟩,
    fun t => linear_uniform hr hC (ha t), linear_trace hr hK hp ht⟩

/-- Energy data with exactly the stream supplied by FarSource.energy.
The equation holds in the interior and the curl trace includes both
endpoints. The initial norm estimate is energy_initial. -/
theorem energy {P : EnergyData} {L : PlaneStreams 2 2}
    (hr : EnergyResult K P ζ ρ (energyStream L K P) B L.cost C)
    (hK : Body K) (hp : P.Valid K) :
    let ψ := energyStream L K P
    let w := corrected ζ ρ P.z ψ
    equation (Ioo 0 P.T) P.h w (coefficients ζ ρ P.h P.z P.f ψ B) ∧
    (∀ s ∈ Icc 0 P.T, MemLp (w s) 2 volume ∧ Solenoidal univ (w s)) ∧
    (⨆ s ∈ Icc 0 P.T, eLpNorm (w s) 2 volume) < ⊤ ∧
    curlContinuous (Icc 0 P.T) w ∧
    ∀ g, SmoothTest univ g →
      (∫ y, curlTerm (w 0 y) g y) = maskedPair (exterior K P.a) ζ ρ P.z₀ g := by
  have hψ := fun s (hs : s ∈ Icc 0 P.T) => energy_potential L hK hp hs
  have hb := energy_closed hr hK hp L.finite hψ
  exact ⟨equation_of_system hr.toSystem, hb.1, hb.2, energy_trace hr hK hp L.finite hψ⟩

end Finn.CurlFlow
