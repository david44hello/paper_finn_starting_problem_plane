-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.WindowInputs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ClassicalData

open FixedDomain Window

/-! Single lag data for a Stokes semigroup. The approximation conditions
specify which extensions of the smooth operators are being used. No
bounds uniform in the lag or the obstacle are imposed by these conditions. -/

def div (F : Force) : Field := fun x => ∑ j, Dx j (fun y => F y j) x

def vel (D : Data) (a τ : ℝ) (f : Field) := D.stokesAt a τ (D.projection a f)

/-- Strong extension from the Hilbert space on each ordinary Lᵖ space. -/
def Extends (Ω : Set Plane) (q : ℝ≥0∞) (S : Field → Field) : Prop :=
  ∀ f, MemLp f q (dx Ω) → MemLp (S f) q (dx Ω) ∧
    ∃ u : ℕ → Field, (∀ n, MemLp (u n) q (dx Ω) ∧ MemLp (u n) 2 (dx Ω)) ∧
      Tendsto (fun n => eLpNorm (u n - f) q (dx Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (S (u n) - S f) q (dx Ω)) atTop (𝓝 0)

/-- The stress operator is the strong extension of the projected
velocity applied to the ordinary divergence of a smooth compact tensor. -/
def Divergence (Ω : Set Plane) (q : ℝ≥0∞) (S : Field → Field) (R : Force → Field) : Prop :=
  ∀ F, MemLp F q (dx Ω) → MemLp (R F) q (dx Ω) ∧ Solenoidal Ω (R F) ∧
    ∃ U : ℕ → Force, (∀ n, SmoothTest Ω (U n)) ∧
      Tendsto (fun n => eLpNorm (U n - F) q (dx Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (S (div (U n)) - R F) q (dx Ω)) atTop (𝓝 0)

structure BaseVelocity (K : Set Plane) (D : Data) : Prop where
  body : Body K
  estimates : DanShibata K D.stokes
  bound : ProjectionBound K D.project
  normal : ∀ p : ℝ, 1 < p → ∀ f, MemLp f (ENNReal.ofReal p) (dx Kᶜ) →
    Solenoidal Kᶜ (D.project f)
  low : VolterraBridge.LowStokes K D.raw D.projection
  restart : VolterraRestart.LowLaws K D.raw D.projection
  parts : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ q : ℝ, 1 < q → q ≤ 2 →
    VolterraSolenoidal.StokesParts K D.raw a q 0

/-- Symmetry of the projected Hilbert action at each positive lag. -/
def Reciprocity (K : Set Plane) (D : Data) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ τ > 0, ∀ f g,
    let Ω := exterior K a
    MemLp f 2 (dx Ω) → MemLp g 2 (dx Ω) →
      pairing Ω (vel D a τ f) g = pairing Ω f (vel D a τ g)

structure Velocity (K : Set Plane) (D : Data) : Prop extends BaseVelocity K D where
  interior : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ τ > 0, ∀ p : ℝ, 1 < p → p ≤ 2 →
    ∀ f, MemLp f (ENNReal.ofReal p) (dx (exterior K a)) →
      ContDiffOn ℝ 1 (vel D a τ f) (exterior K a)
  extension : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ τ > 0, ∀ p : ℝ, 1 < p →
    Extends (exterior K a) (ENNReal.ofReal p) (vel D a τ)
  velocity : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ τ > 0, ∀ p : ℝ, 2 ≤ p → ∀ f,
    let Ω := exterior K a
    MemLp f (ENNReal.ofReal p) (dx Ω) → Solenoidal Ω f →
    Solenoidal Ω (D.stokesAt a τ f) ∧ D.stokesAt a τ f =ᵐ[dx Ω] vel D a τ f

structure Symmetric (K : Set Plane) (D : Data) : Prop extends Velocity K D where
  hilbert : Reciprocity K D

structure Fixed (K : Set Plane) (D : Data) : Prop extends Symmetric K D where
  divergence : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ s t : ℝ, s < t → ∀ q : ℝ, 2 ≤ q →
    Divergence (exterior K a) (ENNReal.ofReal q) (vel D a (t-s)) (D.stress a t s)

end Finn.ClassicalData
