-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraTopRestart
public import Finn.VolterraDuhamel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraTop
open Window

/-! The two independently constructed branches of the Section 2 formula.
Import Finn.VolterraTopBridge for the high-exponent construction alone. -/

open VolterraBridge

variable {K : Set Plane} {T : Evolution} {P : Projection}

/-- The low branch uses the differentiated formula. For q > 2 the first
column of the velocity is inserted into the zero-speed divergence operator.
The only compatibility hypotheses for the two series concern velocities. -/
theorem formulas (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hl : LowRep K T P)
    (H : HighStokes K T P) (hr : HighRep K T P) : Formulas K T P := by
  intro b a ha h hh s t ht q hq f hf
  exact ⟨fun _ hqr hr' => tested_low hK hs hp L hi hl ha hh b s ht hq hf hqr hr',
    fun hq' => tested_high hs hp H hr ha hh b s ht hq' hf⟩

end Finn.VolterraTop
