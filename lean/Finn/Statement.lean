-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields
public import Finn.WakeProduct

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-- Spatial size on the union of the near region and the wake. -/
def sizeX (Ω : Set Plane) (u : Field) : ℝ≥0∞ := xSlice Ω (fun y => ‖u y‖)
def sizeZ (Ω : Set Plane) (F : Force) : ℝ≥0∞ := zSlice Ω (fun y => matrixSize (F y))

def UniformLimit (Ω : Set Plane) (u : Flow) (U : Field) : Prop :=
  Tendsto (fun t => eLpNorm (u t - U) ⊤ (dx Ω)) atTop (𝓝 0)

/-- A solution unique up to spatial null sets at each time, including time zero.
The extra estimate for rest uses equality in L². -/
def StartingConclusion (Ω : Set Plane) (E U : Field) (h : ℝ → ℝ)
    (u₀ : Field) (ε : ℝ) : Prop :=
  ∃ u, WeakSolution Ω E h u₀ u ∧
    (∀ v, WeakSolution Ω E h u₀ v → Same Ω v u) ∧ UniformLimit Ω u U ∧
    ((u₀ =ᵐ[dx Ω] 0) → ∀ t ≥ 0, sizeX Ω (u t) ≤ ENNReal.ofReal ε)

/-- Theorem 1. A single pair of thresholds and one modulus work for all
admissible speeds and all initial data on this body. The steady field is
specified in the finite Dirichlet class in which Korobkov and Ren give
uniqueness. Use of extended norms retains the finiteness requirements. -/
def StartingProblem (K : Set Plane) : Prop :=
  ∃ (a₀ c₀ : ℝ) (ε : ℝ → ℝ), 0 < a₀ ∧ a₀ ≤ 1/4 ∧ 0 < c₀ ∧
    Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    ∀ a ∈ Ioc 0 a₀, 0 ≤ ε a ∧
    ∃ U, Steady (exterior K a) U ∧ sizeX (exterior K a) U ≤ ENNReal.ofReal (ε a) ∧
      (∀ V, Steady (exterior K a) V → V =ᵐ[dx (exterior K a)] U) ∧
      ∀ E, Lift E → ∀ h, Start h → ∀ u₀, Datum (exterior K a) u₀ →
        ε a * (eLpNorm u₀ 2 (dx (exterior K a))).toReal ≤ c₀ →
        StartingConclusion (exterior K a) E U h u₀ (ε a)

/-- The Euclidean size of the tensor with columns vᵢ u is the product
of the Euclidean sizes. -/
theorem matrixSize_tensor (u v : Field) (y : Plane) :
    matrixSize (tensor u v y) = ‖u y‖ * ‖v y‖ := by
  have h : ∑ i, ‖v y i‖ ^ 2 = ‖v y‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
  unfold matrixSize tensor
  simp_rw [norm_smul, mul_pow]
  rw [← Finset.sum_mul, h, ← mul_pow, Real.sqrt_sq (by positivity), mul_comm]

theorem product_estimate (Ω : Set Plane) (u v : Field) :
    sizeZ Ω (tensor u v) ≤ sizeX Ω u * sizeX Ω v := by
  unfold sizeX sizeZ
  simp_rw [matrixSize_tensor]
  exact zSlice_mul_le Ω (fun y => ‖u y‖) (fun y => ‖v y‖)

end Finn
