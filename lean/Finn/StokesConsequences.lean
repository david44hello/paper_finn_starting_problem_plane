-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StokesIdentification
public import Finn.StokesOrbit
public import Finn.StokesZeroTrace
public import Finn.StokesTestLimit
public import Finn.StokesGradientLimit
public import Finn.DuhamelForward

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesConsequences

open VolterraJoint AnnulusBuild

/-- Only the tested velocity equation and its velocity trace at zero.
The derivative trace is obtained from the equation by duality. -/
def VelocityLaw (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ f, MemLp f 4 (dx (exterior K a)) →
    Solenoidal (exterior K a) f →
    let Ω := exterior K a
    let V := fun t => T.forward a 0 t 0 f
    MildWeak.Equation Ω 0 0 V ∧ MildWeak.Trace Ω 0 V (pairing Ω f)

/-- The transverse zero-extension identity is needed only for positive
lags, compact solenoidal initial data and one fixed scale at a time. -/
def Transverse (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ f, DualMild.Probe (exterior K a) f → ∀ t > 0,
    let Ω := exterior K a
    let v := T.forward a 0 t 0 f
    ∀ g, SmoothTest univ g → pairing Ω (Dx 1 v) g = -pairing Ω v (Dx 1 g)

variable {K : Set Plane} {T : Evolution} {P : Window.Projection}

theorem regular (A : Operators K T P) (op : WindowInputs K T P)
    (hs : VelocityLaw K T) (hb : Transverse K T) : DualMild.StokesRegular K T := by
  have hL := StokesTestLimit.pairing A op hs
  obtain ⟨hvel,hgrad⟩ := StokesGradientLimit.of_inputs A.body op hL
  apply StokesOrbit.regular A hvel hgrad hL
  intro a ha g hg s hpos
  have hd := Geometry.datum_of_smoothTest hg.1 hg.2
  have hv := DualMild.forward_datum A.window A.compose ha zero_speed hpos hd
  obtain ⟨V,D,_,_,horb⟩ := A.orbits ha zero_speed hd
  have hm := (A.gradient_mem ha zero_speed hd (horb 0) hpos).ae_eq ((horb 0).gradient _ hpos)
  rw [add_zero] at hm
  apply StokesZeroTrace.zeroTrace A.body ha.1 hv hm
  intro i q hq
  fin_cases i
  · exact op.compatible.parts a ha 2 (by norm_num) le_rfl s hpos g
      (by simpa only [VolterraSpace.Good, Datum, ENNReal.ofReal_ofNat] using hd) q hq
  · exact hb a ha g hg s hpos q hq

end Finn.StokesConsequences
