-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ClassicalOff
public import Finn.ClassicalCompose
public import Finn.ClassicalDiagonal
public import Finn.StokesConsequences

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ClassicalData

open FixedDomain

variable {K : Set Plane} {D : Data}

/-- The mixed-exponent and stress identities for arbitrary data are
consequences of strong extension, Hilbert symmetry and the low estimates. -/
theorem Fixed.duality (H : Fixed K D) : Window.Duality K D.raw D.projection := by
  have hscale : StokesScaling K D.raw D.stokes := by
    intro a ha s t _ q _ f _ _ y _
    simp only [pull, Data.raw, Data.stokesAt, inv_smul_smul₀ ha.1.ne']
  exact ClassicalOff.duality H (uniform_stokes H.body hscale H.estimates)
    (uniform_projection (D.projectionScaling H.body H.normal) H.bound)
    (ClassicalDiagonal.diagonal H)

/-- Restart on the high exponents and for stress forcing is proved
by low-exponent duality and the low semigroup law. -/
theorem Fixed.valid (H : Fixed K D) : Data.Valid K D :=
  ⟨H.estimates,H.bound,H.normal,H.body,
    ClassicalCompose.composition H H.duality,H.duality,H.low,H.parts⟩

theorem Fixed.restart_evolution (H : Fixed K D) :
    VolterraRestart.LowLaws K (D.evolution K) D.projection := by
  intro a ha q hq hq'
  have e : (D.evolution K).forward a 0 = D.raw.forward a 0 :=
    VolterraSelect.zero_run _ _ _ _
  obtain ⟨hs,hc,hp⟩ := H.restart a ha q hq hq'
  constructor
  · simp only [e]; exact hs
  · simp only [e]; exact hc
  · simp only [e]; exact hp

/-- The regularity fields evaluate the constructed family only at zero
speed. The projection and semigroup are on the single original exterior.
The stress extension is supplied on every rescaled exterior. -/
structure Basic (K : Set Plane) (D : Data) : Prop extends Fixed K D where
  smoothing : InteriorLift.StokesRegular K (D.evolution K) D.projection

theorem Basic.inputs (H : Basic K D) : WindowInputs K (D.evolution K) D.projection :=
  ⟨⟨D,H.valid,rfl,rfl⟩,H.restart_evolution,H.smoothing⟩

structure Equations (K : Set Plane) (D : Data) : Prop extends Basic K D where
  tested : StokesConsequences.VelocityLaw K (D.evolution K)
  transverse : StokesConsequences.Transverse K (D.evolution K)

end Finn.ClassicalData
