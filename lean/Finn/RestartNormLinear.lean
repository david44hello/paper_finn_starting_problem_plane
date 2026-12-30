-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution
public import Finn.EnergyTestCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestartNorm

/-- The linear weak-to-mild input common to the two late-time arguments.
The zero-trace energy field has L² body and divergence forcing. Only the
equation on the open subinterval (s,t) is used. The weakly continuous
representative supplies both endpoints. -/
def LinearMild (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h →
    ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (z b : Flow) (F G : Stress),
    let Ω := exterior K a
    EnergyTest.Admissible Ω t z G →
    MemLp (Function.uncurry b) 2 (EnergyTest.cylinder Ω t) →
    MemLp (Function.uncurry F) 2 (EnergyTest.cylinder Ω t) →
    (∀ φ, Test Ω (Ioo s t) φ →
      Integrable (EnergyTest.density h z b F φ) (volume.prod (dx Ω)) ∧
      (∫ p, EnergyTest.density h z b F φ p ∂volume.prod (dx Ω)) = 0) →
    ∀ g : Field, SmoothTest Ω g →
      let f := fun r => pairing Ω
        (T.divergence a h t r (F r) + T.projected a h t r (b r)) g
      IntegrableOn f (Ioo s t) ∧
      pairing Ω (z t) g = pairing Ω (T.forward a h t s (z s)) g + ∫ r in Ioo s t, f r

end Finn.RestartNorm
