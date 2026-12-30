-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderPower

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialEmbedding

open Holder

local instance fact8 : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev L (Ω : Set Plane) := Lp Vec 8 (dx Ω)
def lag (n : ℕ) : ℝ := (1/2 : ℝ) ^ n

/-- Fixed-domain regularization in L⁸. Evaluations are specified for
strictly positive times only. The second spatial estimate is Lipschitz
at each such time, with the cost of one heat derivative. -/
structure Heat (Ω : Set Plane) where
  S : ℝ → L Ω →L[ℝ] L Ω
  ev : ℝ → Plane → L Ω →L[ℝ] Vec
  realizes : ∀ t ∈ Ioc (0:ℝ) 1, ∀ f, (fun x => ev t x f) =ᵐ[dx Ω] S t f
  double : ∀ t ∈ Ioc (0:ℝ) (1/2), ∀ x ∈ closure Ω, ∀ f, ev (2*t) x f = ev t x (S t f)
  C : ℝ
  positive : 0 < C
  sup : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ closure Ω, ∀ f, ‖ev t x f‖ ≤ C * t ^ (-(1/8:ℝ)) * ‖f‖
  lip : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ f,
    dist (ev t x f) (ev t y f) ≤ C * t ^ (-(5/8:ℝ)) * ‖f‖ * dist x y

/-- An increment estimate for a quarter power of the shifted operator. -/
structure Input (Ω : Set Plane) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  heat : Heat Ω
  embed : Y →L[ℝ] L Ω
  inj : Function.Injective embed
  D : ℝ
  positive : 0 < D
  step : ∀ t ∈ Ioc (0:ℝ) 1, ∀ w, ‖heat.S t (embed w) - embed w‖ ≤ D * t ^ (1/4:ℝ) * ‖w‖

variable {Ω : Set Plane} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def approx (A : Input Ω Y) (n : ℕ) (x : Plane) (w : Y) := A.heat.ev (lag n) x (A.embed w)

def Increments (A : Input Ω Y) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ ρ ∈ Ioo (0:ℝ) 1,
    ∀ w, (∀ x ∈ closure Ω, ‖approx A 0 x w‖ ≤ C * ‖w‖) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        dist (approx A 0 x w) (approx A 0 y w) ≤ C * ‖w‖ * dist x y ^ (1/8:ℝ)) ∧
      ∀ n, let Δ := fun x => approx A (n+1) x w - approx A n x w
           (∀ x ∈ closure Ω, ‖Δ x‖ ≤ C * ρ ^ n * ‖w‖) ∧
           ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
             dist (Δ x) (Δ y) ≤ C * ρ ^ n * ‖w‖ * dist x y ^ (1/8:ℝ)

end Finn.SpatialEmbedding
