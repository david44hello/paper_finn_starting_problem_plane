-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! Section 6. The direct variational proof is linearMild, with the
stronger L² statement testedL2. The following applications also obtain
the required adjoint equation from projected homogeneous regularity. -/

variable {K : Set Plane} {T : Evolution} {P : Window.Projection}

/-- The Stokes input to ReverseFlow, using the Section 6 assumptions.
This argument does not require a forced solution operator. -/
theorem stokesMild_of_projected (hK : Body K) (ht : Testing K)
    (hs : Window.Stokes K T) (hq : Window.Helmholtz K P) (hc : Window.Composition K T)
    (hd : Window.Duality K T P) (hwg : Window.WeightedGradient K T) (hF : Window.Formulas K T P)
    (hi : Adjoint.Diagonal K T) (hp : Tested.ProjectionLaws K T P)
    (hgrad : Gradient K T P) (hr : ReverseFlow.ContinuousSlices K T)
    (hl : MildWeak.SpatialLaws K T) (hreg : LiftMild.ProjectedRegular K T)
    (hx : InitialPerturb.Existence K) : ReverseFlow.StokesMild K T :=
  stokesMild_of_regular hK ht hs hq hc hd hwg hF hi hp hgrad hr hl
    (stokesRegular hreg) (density_of_existence ht hx)

/-- Discharge both inputs from the Section 6 existence and testing
assumptions and the projected regularity used in the lift construction.
Only the regularity of single projected zero-speed orbits is used. -/
theorem equations_of_projected (hK : Body K) (ht : Testing K)
    (hs : Window.Stokes K T) (hq : Window.Helmholtz K P) (hc : Window.Composition K T)
    (hd : Window.Duality K T P) (hwg : Window.WeightedGradient K T) (hF : Window.Formulas K T P)
    (hi : Adjoint.Diagonal K T) (hp : Tested.ProjectionLaws K T P)
    (hgrad : Gradient K T P) (hr : ReverseFlow.ContinuousSlices K T)
    (hl : MildWeak.SpatialLaws K T) (hz : LiftMild.Solver K)
    (hreg : LiftMild.ProjectedRegular K T) (hx : InitialPerturb.Existence K) :
    AdjointEquation K T ∧ RestartNorm.LinearMild K T := by
  have hv := adjoint_of_projected hK ht hs hq hc hd hwg hF hi hp hgrad hr hl
    (ReverseFlow.zeroSolver hz) (stokesRegular hreg) (density_of_existence ht hx)
  exact ⟨hv, linearMild_of_existence ht (Window.window_of_stokes hs hq hc hd hwg hF)
    hc hq hd hp hi hv hgrad hx⟩

end Finn.DualMild
