-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildProjected

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

open AnnulusBuild (zero_speed)

/-! An alternative to assuming the adjoint energy equation. First
derive the zero-speed tested formula from the projected homogeneous
orbit. Only then use ReverseFlow to identify the adjoint with drift.
The two stages are independent of any input weak-to-mild law. -/

variable {K : Set Plane} {T : Evolution} {P : Window.Projection} {a s t : ℝ}

private theorem projected_zero (hw : Window K T) (hc : Window.Composition K T)
    (hq : Window.Helmholtz K P) (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hden : Density (exterior K a)) (hst : s < t) :
    T.projected a 0 t s 0 =ᵐ[dx (exterior K a)] 0 := by
  have hz := Geometry.datum_zero (exterior K a)
  refine (projected_forward hw hc hq hd hp ha hden zero_speed hst hz).trans ?_
  refine eq_of_probes hden (forward_datum hw hc ha zero_speed hst hz) hz fun q hq' => ?_
  rw [initial_pair hw hd hp ha zero_speed hst hq' hz]
  simp [pairing]

/-- Weak-to-mild with zero drift, on an arbitrary fixed interval (0,t).
Only the homogeneous adjoint at zero speed occurs in this proof. -/
theorem stokesMild (ht : Testing K) (hw : Window K T) (hc : Window.Composition K T)
    (hq : Window.Helmholtz K P) (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (hi : Adjoint.Diagonal K T) (hgrad : Gradient K T P)
    (hden : ∀ a ∈ Ioc (0:ℝ) (1/4), Density (exterior K a))
    (hzero : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ t > 0, OrbitEquation K T a 0 t t) :
    ReverseFlow.StokesMild K T := by
  rintro a ha t hpos z F Ω ⟨G,hG⟩ hF hz g hg
  have hv : OrbitEquation K T a 0 t (t-0) := by rw [sub_zero]; exact hzero _ ha t hpos
  obtain ⟨hint,_,he⟩ := testedL2_at (b := 0) ht hw hc hq hd hp hi hv hgrad ha (hden a ha)
    zero_speed le_rfl hpos hG MemLp.zero hF hz (smooth_mem hg)
  have heq : integralTest Ω (response T a 0 t 0 F) g =ᵐ[volume.restrict (Ioo 0 t)]
      fun u => pairing Ω (T.divergence a 0 t u (F u)) g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine pairing_congr ?_ EventuallyEq.rfl
    filter_upwards [projected_zero hw hc hq hd hp ha (hden a ha) hu.2] with y hy
    simp [response,hy]
  exact ⟨hint.congr heq, he.trans (congrArg (_ + ·) (integral_congr_ae heq))⟩

/-- The projected homogeneous Stokes orbit gives the full tested
zero-speed formula, before any use of the adjoint energy equation. -/
theorem stokesMild_of_regular (hK : Body K) (ht : Testing K)
    (hs : Window.Stokes K T) (hq : Window.Helmholtz K P) (hc : Window.Composition K T)
    (hd : Window.Duality K T P) (hwg : Window.WeightedGradient K T) (hF : Window.Formulas K T P)
    (hi : Adjoint.Diagonal K T) (hp : Tested.ProjectionLaws K T P)
    (hgrad : Gradient K T P) (hr : ReverseFlow.ContinuousSlices K T)
    (hl : MildWeak.SpatialLaws K T) (hreg : StokesRegular K T)
    (hden : ∀ a ∈ Ioc (0:ℝ) (1/4), Density (exterior K a)) :
    ReverseFlow.StokesMild K T := by
  have hw := Window.window_of_stokes hs hq hc hd hwg hF
  refine stokesMild ht hw hc hq hd hp hi hgrad hden ?_
  intro a ha t hpos
  have ho : IsOpen (exterior K a) :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl
  exact orbitEquation_zero hw hc hq hd hp hF hi hl hreg ha (hden a ha) hpos
    (fun g hg => ReverseFlow.joint ho hw hs hq hc hd hwg hF hr ha zero_speed t hg.1 hg.2 t)

/-- The time-reversed energy equation from the zero-speed single-datum
projected regularity and the zero-data Stokes solver. -/
theorem adjoint_of_projected (hK : Body K) (ht : Testing K)
    (hs : Window.Stokes K T) (hq : Window.Helmholtz K P) (hc : Window.Composition K T)
    (hd : Window.Duality K T P) (hwg : Window.WeightedGradient K T) (hF : Window.Formulas K T P)
    (hi : Adjoint.Diagonal K T) (hp : Tested.ProjectionLaws K T P)
    (hgrad : Gradient K T P) (hr : ReverseFlow.ContinuousSlices K T)
    (hl : MildWeak.SpatialLaws K T) (hz : ReverseFlow.ZeroSolver K)
    (hreg : StokesRegular K T)
    (hden : ∀ a ∈ Ioc (0:ℝ) (1/4), Density (exterior K a)) :
    AdjointEquation K T :=
  ReverseFlow.adjointEquation_of_stokes hK hs hq hc hd hwg hF hi hr hz
    (stokesMild_of_regular hK ht hs hq hc hd hwg hF hi hp hgrad hr hl hreg hden)

end Finn.DualMild
