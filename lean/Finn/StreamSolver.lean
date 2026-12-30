-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StreamIdentity
public import Finn.StreamFamily
public import Finn.StreamNormal
public import Finn.StreamAnnular
public import Finn.StreamParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StreamBuild

open Vorticity FarSource

/-- A single normalized stream operator for all eligible velocity families.
The two exponents need not agree. The global hypothesis is used for local
integrability, while the spatial estimate uses only the annulus. -/
theorem solver {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 < r) (ht : r < ⊤) :
    ∃ L : PlaneStreams p r, L.Families := by
  obtain ⟨ρ,hρ⟩ := exists_weight
  obtain ⟨C,hC,h⟩ := StreamAnnular.annularBound StreamParts.divParts r hr ht
  refine ⟨⟨fun u => normalize (stream ρ u),C,hC,?_⟩,
    fun I hI v hv _ => joint ρ hρ I hI v hv⟩
  intro u hu hs hm
  have hi := hu.locallyIntegrable hp
  have hl := stream_local hρ hi
  have hw := stream_weak hρ hi hs
  exact ⟨normalize_local hl,normalize_weak hl hw,normalize_zero hl,h u hi hm _ hl hw⟩

end Finn.StreamBuild
