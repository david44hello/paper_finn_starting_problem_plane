-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarBridge
public import Finn.MildWeakIntegral
public import Finn.MildWeakParts
public import Finn.MildWeakPropagation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! From the tested mild identity (9) to the pressure-free weak
momentum equation used in Lemma 5. All operator inputs are independent
of the trajectory, the forcing history and the lift. -/

variable {K : Set Plane} {T : Evolution} {E : Field} {Q : Window.Projection}

/-- Every trajectory solution satisfies the distributional equation,
including the integrability assertion in `Momentum`. -/
theorem momentumLaw (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hq : Window.Helmholtz K Q) (hid : Smoothing.Projected K T Q) (hl : Laws K T) :
    FarBridge.MomentumLaw K T E := by
  intro P hp φ hφ
  obtain ⟨s,b,hs,hb,hsb,ht⟩ := window hp.2.2.1 hφ
  have hg := smooth_of_test ht
  obtain ⟨hi,hv,hf,he⟩ := reduce hp hb (FreeLift.continuous_speed hp.2.2.1) ht
  refine ⟨hi,he.trans ?_⟩
  have ha := duhamel hw hq hid hl hE hp hs hb hsb ht
  have hu := source_integrable hK hE hp.2.2.1 hg
  obtain ⟨hr,hc⟩ := lift_cancel hK hE hp.2.2.1 hsb hg
  have hx := ae_restrict_of_forall_mem (μ := volume) (measurableSet_Ioo (a := s) (b := b))
    (fun _ ht' => split_lift hK hE hp hg (Tested.earlier hp.2.2.1 hb ht'.2))
  dsimp only at ha hx
  erw [integral_congr_ae hx, integral_add hv (hr.sub hu), integral_sub hr hu, hc,
    integral_sub hf hu] at ha
  linear_combination ha

/-- Variant requiring only fixed spatial tests. Composition gives the
interior equations for both source orbits from the one forward equation.
The three initial traces are on compact solenoidal spatial tests. -/
theorem momentumLaw_of_spatial (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hq : Window.Helmholtz K Q) (hid : Smoothing.Projected K T Q)
    (hc : Window.Composition K T) (hl : SpatialLaws K T) :
    FarBridge.MomentumLaw K T E :=
  momentumLaw hK hE hw hq hid (hl.laws hw hq hid hc)

end Finn.MildWeak
