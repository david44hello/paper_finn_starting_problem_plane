-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

open scoped ContDiff

/-! The space variable has ordinary Lebesgue measure in product coordinates.
Velocity has the Euclidean norm. Matrix fields are written by columns. -/

abbrev Vec := EuclideanSpace ℝ (Fin 2)
abbrev Field := Plane → Vec
abbrev Flow := ℝ → Field
abbrev Tensor := Fin 2 → Vec
abbrev Force := Plane → Tensor
abbrev Stress := ℝ → Force

def e₁ : Vec := !₂[1, 0]
def axis (i : Fin 2) : Plane := if i = 0 then (1, 0) else (0, 1)
def Dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (u : Plane → E) (y : Plane) : E := fderiv ℝ u y (axis i)
def grad (u : Field) (y : Plane) : Tensor := fun i => Dx i u y
def divV (u : Field) (y : Plane) : ℝ := ∑ i, Dx i u y i
def lap (u : Field) (y : Plane) : Vec := ∑ i, Dx i (Dx i u) y
def tensor (u v : Field) : Force := fun y i => (v y i) • u y
def matrixSize (A : Tensor) : ℝ := Real.sqrt (∑ i, ‖A i‖ ^ 2)
def pair (A B : Tensor) : ℝ := ∑ i, inner ℝ (A i) (B i)

def disk (R : ℝ) := {y : Plane | radius y < R}
def exterior (K : Set Plane) (a : ℝ) := (image (fun y => a • y) K)ᶜ
def dx (Ω : Set Plane) : Measure Plane := volume.restrict Ω

/-- Smooth boundary is expressed by regular local defining functions,
with the compact body on the nonpositive side. -/
def Body (K : Set Plane) : Prop :=
  K.Nonempty ∧ K ⊆ disk 1 ∧ IsCompact K ∧ IsConnected K ∧ IsConnected Kᶜ ∧
  ∀ x ∈ frontier K, ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
    ∃ ρ : Plane → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      ∀ y ∈ U, y ∈ K ↔ ρ y ≤ 0

/-- Extend the speed by zero to negative times. -/
def Start (h : ℝ → ℝ) : Prop :=
  Continuous h ∧ Monotone h ∧ (∀ t ≤ 0, h t = 0) ∧ (∀ t ≥ 1, h t = 1)

def Lift (E : Field) : Prop :=
  ContDiff ℝ ∞ E ∧ HasCompactSupport E ∧ tsupport E ⊆ disk 1 ∧
  (∀ y, divV E y = 0) ∧ ∀ y ∈ disk (1/2), E y = e₁

def SmoothTest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set Plane) (v : Plane → E) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω

/-- Testing against gradients on the whole plane encodes the zero normal
trace, in addition to the distributional divergence equation in the fluid. -/
def Solenoidal (Ω : Set Plane) (u : Field) : Prop :=
  ∀ φ : Plane → ℝ, SmoothTest univ φ →
    (∫ y, ∑ i, u y i * Dx i φ y ∂dx Ω) = 0

def Datum (Ω : Set Plane) (u : Field) : Prop :=
  MemLp u 2 (dx Ω) ∧ Solenoidal Ω u

/-- The graph closure of differentiation on compactly supported smooth
fields. This specifies H¹₀ and its spatial weak gradient together. -/
def ZeroTrace (Ω : Set Plane) (v : Field) (G : Force) : Prop :=
  MemLp v 2 (dx Ω) ∧ MemLp G 2 (dx Ω) ∧
  ∃ f : ℕ → Field, (∀ n, SmoothTest Ω (f n)) ∧
    Tendsto (fun n => eLpNorm (f n - v) 2 (dx Ω)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (grad (f n) - G) 2 (dx Ω)) atTop (𝓝 0)

def WeakContinuous (Ω : Set Plane) (u : Flow) : Prop :=
  (∀ t ≥ 0, MemLp (u t) 2 (dx Ω)) ∧
  ∀ v : Field, MemLp v 2 (dx Ω) →
    ContinuousOn (fun t => ∫ y, inner ℝ (u t y) (v y) ∂dx Ω) (Ici 0)

def EnergyClass (Ω : Set Plane) (v : Flow) (T : ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Ioo 0 T)).prod (dx Ω)) ∧
  (⨆ t ∈ Icc (0:ℝ) T, eLpNorm (v t) 2 (dx Ω)) < ⊤ ∧
  ∃ G : Stress, MemLp (Function.uncurry G) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), ZeroTrace Ω (v t) (G t)

/-- Smooth, compactly supported, solenoidal tests in the open time cylinder. -/
def Test (Ω : Set Plane) (I : Set ℝ) (φ : Flow) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry φ) ∧ HasCompactSupport (Function.uncurry φ) ∧
  tsupport (Function.uncurry φ) ⊆ I ×ˢ Ω ∧ ∀ t y, divV (φ t) y = 0

/-- The distributional equation u_t + h ∂₁u − Δu + ∇p = div F.
The test field removes pressure. -/
def Momentum (Ω : Set Plane) (I : Set ℝ) (h : ℝ → ℝ) (u : Flow) (F : Stress) : Prop :=
  ∀ φ, Test Ω I φ →
    let terms := fun p : ℝ × Plane =>
      inner ℝ (u p.1 p.2) (deriv (fun t => φ t p.2) p.1 +
        h p.1 • Dx 0 (φ p.1) p.2 + lap (φ p.1) p.2) - pair (F p.1 p.2) (grad (φ p.1) p.2)
    Integrable terms (volume.prod (dx Ω)) ∧ (∫ p, terms p ∂volume.prod (dx Ω)) = 0

def Same (Ω : Set Plane) (u v : Flow) : Prop :=
  ∀ t ≥ 0, u t =ᵐ[dx Ω] v t

def WeakSolution (Ω : Set Plane) (E : Field) (h : ℝ → ℝ) (u₀ : Field) (u : Flow) : Prop :=
  WeakContinuous Ω u ∧ (u 0 =ᵐ[dx Ω] u₀) ∧
  (∀ t ≥ 0, Solenoidal Ω (u t + h t • E)) ∧
  (∀ T > 0, EnergyClass Ω (fun t => u t + h t • E) T) ∧
  Momentum Ω (Ioi 0) h u (fun t => -tensor (u t) (u t))

/-- Classical stationary velocity in the body frame with finite Dirichlet integral. -/
def Steady (Ω : Set Plane) (U : Field) : Prop :=
  ContDiffOn ℝ ∞ U Ω ∧ ContinuousOn U (closure Ω) ∧
  (∀ y ∈ frontier Ω, U y = -e₁) ∧
  Tendsto U (comap radius atTop) (𝓝 0) ∧ MemLp (grad U) 2 (dx Ω) ∧
  ∃ π : Plane → ℝ, ContDiffOn ℝ ∞ π Ω ∧ ∀ y ∈ Ω, divV U y = 0 ∧
    ∀ i, Dx 0 U y i - lap U y i +
      (∑ j, Dx j (fun z => tensor U U z j) y i) + Dx i π y = 0

end Finn
