-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.StokesColumnProofCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesColumnProof

open FixedDomain Window VolterraBridge VolterraSolenoidal

/-! The core proof precedes WindowInputs. Here we construct the
existing input records using the raw zero-speed maps only. -/

variable {K : Set Plane} {D : FixedDomain.Data}

/-- Scale the one-body velocity estimates and projection bound directly
on the raw data, before establishing any consistency of the series. -/
theorem raw_laws (hK : Body K) (hs : DanShibata K D.stokes)
    (hb : ProjectionBound K D.project)
    (hn : ∀ p : ℝ, 1 < p → ∀ f, MemLp f (ENNReal.ofReal p) (dx Kᶜ) →
      Solenoidal Kᶜ (D.project f))
    (hc : Composition K D.raw) (hd : Duality K D.raw D.projection) :
    VolterraTop.Laws K D.raw D.projection := by
  have hscale : StokesScaling K D.raw D.stokes := by
    intro a ha s t _ q _ f _ _ y _
    simp only [pull, Data.raw, Data.stokesAt, inv_smul_smul₀ ha.1.ne']
  exact ⟨uniform_stokes hK hscale hs, uniform_projection (D.projectionScaling hK hn) hb, hc, hd⟩

/-- Freezing the constructed evolution recovers precisely the raw maps. -/
theorem frozen_eq_raw (D : FixedDomain.Data) (K : Set Plane) :
    VolterraTop.frozen (D.evolution K) = D.raw := by
  have hp (a : ℝ) : (D.evolution K).projected a 0 = D.raw.projected a 0 := by
    funext t s f
    change (D.evolution K).forward a 0 t s (D.projection a f) = _
    rw [Data.evolution, VolterraSelect.zero_run]
    rfl
  simp only [VolterraTop.frozen, hp]
  simp only [Data.evolution, VolterraSelect.zero_run, VolterraSelect.zero_stress]
  rfl

end Finn.StokesColumnProof
