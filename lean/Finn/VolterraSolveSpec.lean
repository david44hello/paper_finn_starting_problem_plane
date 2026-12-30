-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Finn.VolterraSolve

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Strong operator measurability in the two time variables, tested at each
fixed vector. No topology on the space of operators is needed here. -/
def Action (A : ℝ → ℝ → Y →L[ℝ] Y) : Prop :=
  ∀ x : Y, StronglyMeasurable (fun p : ℝ × ℝ => A p.1 p.2 x)

def KernelBound (A : ℝ → ℝ → Y →L[ℝ] Y) (C : ℝ) : Prop :=
  ∀ t : ℝ, ∀ u ∈ Ioo 0 t, ∀ x : Y, ‖A t u x‖ ≤ C * (t-u) ^ (-(1/2:ℝ)) * ‖x‖

/-- The equation and Bochner integrability hold at every positive time.
Only the restriction to positive times is prescribed. -/
structure Solution (A : ℝ → ℝ → Y →L[ℝ] Y) (g v : ℝ → Y) : Prop where
  meas : StronglyMeasurable v
  bound : ∀ k : ℝ, 0 < k → ∃ M : ℝ, 0 < M ∧
    ∀ t ∈ Ioc 0 k, t ^ (1/2:ℝ) * ‖v t‖ ≤ M
  integrable : ∀ t : ℝ, 0 < t → IntegrableOn (fun u => A t u (v u)) (Ioo 0 t)
  eqn : ∀ t : ℝ, 0 < t → v t = g t + ∫ u in Ioo 0 t, A t u (v u)

/-- The diagonal Volterra construction for the differentiated Duhamel
formula in Section 2. The kernel and datum may have different constants. -/
def Target (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ (A : ℝ → ℝ → Y →L[ℝ] Y) (g : ℝ → Y) (C G : ℝ), 0 < C → 0 ≤ G →
    Action A → KernelBound A C → StronglyMeasurable g →
    (∀ t : ℝ, 0 < t → ‖g t‖ ≤ G * t ^ (-(1/2:ℝ))) →
    ∃ v : ℝ → Y, Solution A g v ∧ ∀ w : ℝ → Y, Solution A g w → EqOn v w (Ioi 0)

end Finn.VolterraSolve
