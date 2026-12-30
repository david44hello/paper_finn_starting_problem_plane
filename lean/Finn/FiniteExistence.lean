-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteDual
public import Finn.FiniteTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteExistence


open scoped ContDiff
open Finn.Finite EnergyTest
variable {Ω : Set Plane} {k : ℝ} {h : Speed} {φ ψ u b c e : Flow} {F G : Stress}

open FiniteTests

theorem range_J (Ω : Set Plane) (k : ℝ) :
    (LinearMap.range (J Ω k) : Set (Y Ω k)) = Jets Ω k := by
  ext x
  constructor
  · rintro ⟨φ,rfl⟩
    exact ⟨φ.val,φ.property,rfl⟩
  rintro ⟨φ,hφ,rfl⟩
  exact ⟨⟨φ,hφ⟩,rfl⟩

theorem exists_riesz (hk : 0 < k) (hh : MeasurableSpeed h)
    (hbound : ∀ φ, Test Ω (Iio k) φ → ∃ w ∈ Jets Ω k,
      ‖w‖ ≤ (1+k) * ‖pack Ω k (jet φ)‖ ∧
      ‖pack Ω k (jet φ)‖ ^ 2 ≤ 2 * (-inner ℝ w (pack Ω k (adj h φ)))) (b : Flow) (F : Stress) :
    ∃ x, Riesz Ω k h b F x := by
  have hg : ∀ v : tests Ω k, ∃ w ∈ LinearMap.range (J Ω k),
      ‖w‖ ≤ (1+k) * ‖J Ω k v‖ ∧
      ‖J Ω k v‖ ^ 2 ≤ 2 * (-inner ℝ w (A Ω k h hh v)) := by
    intro v
    obtain ⟨w,hw,h₁,h₂⟩ := hbound v.val v.property
    rw [← range_J] at hw
    exact ⟨w,hw,h₁,h₂⟩
  obtain ⟨x,hx,he⟩ := FiniteDual.solve _ _ (pack Ω k (data b F)) _ (by positivity) hg
  rw [range_J] at hx
  exact ⟨x,hx,fun φ hφ => he ⟨φ,hφ⟩⟩

end Finn.FiniteExistence
