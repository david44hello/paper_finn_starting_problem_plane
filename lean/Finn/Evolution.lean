-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Statement

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-! Estimates are propositions on a specified evolution family. The maps are
parameters, so their analytical construction and properties must be supplied
when using a conditional result. Functions in the body are ignored unless
explicitly extended by zero. -/

abbrev Speed := ℝ → ℝ

structure Evolution where
  forward : ℝ → Speed → ℝ → ℝ → Field → Field
  adjoint : ℝ → Speed → ℝ → ℝ → Field → Field
  projected : ℝ → Speed → ℝ → ℝ → Field → Field
  divergence : ℝ → Speed → ℝ → ℝ → Force → Field

def MeasurableSpeed (h : Speed) : Prop := Measurable h ∧ ∀ t, h t ∈ Icc (0 : ℝ) 1

def tensorNorm (Ω : Set Plane) (F : Force) (q : ℝ≥0∞) :=
  eLpNorm (fun y => matrixSize (F y)) q (dx Ω)

def decay (τ q : ℝ) (r : ℝ≥0∞) (loss : ℝ) : ℝ :=
  τ ^ (-(loss + 1 / q - (r⁻¹).toReal))

/-- Lemma 2. The output exponent includes infinity. -/
def Window (K : Set Plane) (T : Evolution) : Prop :=
  ∀ k : ℝ, 0 < k → ∀ q : ℝ, 1 < q → ∀ r : ℝ≥0∞, ENNReal.ofReal q ≤ r →
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h →
    ∀ s t : ℝ, t-s ∈ Ioc 0 k →
    let Ω := exterior K a
    (∀ f : Field, MemLp f (ENNReal.ofReal q) (dx Ω) → Solenoidal Ω f →
      eLpNorm (T.forward a h t s f) r (dx Ω) ≤
        ENNReal.ofReal (C * decay (t-s) q r 0) * eLpNorm f (ENNReal.ofReal q) (dx Ω) ∧
      eLpNorm (T.adjoint a h t s f) r (dx Ω) ≤
        ENNReal.ofReal (C * decay (t-s) q r 0) * eLpNorm f (ENNReal.ofReal q) (dx Ω)) ∧
    (2 ≤ q → ∀ F : Force, MemLp F (ENNReal.ofReal q) (dx Ω) →
      eLpNorm (T.divergence a h t s F) r (dx Ω) ≤
        ENNReal.ofReal (C * decay (t-s) q r (1/2)) * tensorNorm Ω F (ENNReal.ofReal q))

def freeAdjoint (h : Speed) (t τ : ℝ) (g : Field) (y : Plane) : Vec :=
  if τ = 0 then g y else
    let d := ∫ s in t-τ..t, h s
    ∫ z : Plane, (Real.exp (-(radius (y + (d,0) - z) ^ 2) / (4*τ)) /
      (4 * Real.pi * τ)) • g z

def adjointExt (K : Set Plane) (T : Evolution) (a : ℝ) (h : Speed)
    (t τ : ℝ) (g : Field) : Field :=
  (exterior K a).indicator (T.adjoint a h t (t-τ) g)

def AdjointData (a : ℕ → ℝ) (h : ℕ → Speed) (g : Field) (k : ℝ) : Prop :=
  Tendsto a atTop (𝓝[>] 0) ∧ (∀ n, Monotone (h n) ∧ ∀ t, h n t ∈ Icc 0 1) ∧
  SmoothTest ({0}ᶜ : Set Plane) g ∧ (∀ y, divV g y = 0) ∧ 0 < k

/-- Lemma 3 with the free Gaussian translated in the adjoint direction. -/
def VanishingBody (K : Set Plane) (T : Evolution) : Prop :=
  ∀ (a : ℕ → ℝ) (h : ℕ → Speed) (t : ℕ → ℝ) g k, AdjointData a h g k →
    Tendsto (fun n => ⨆ τ ∈ Icc 0 k, eLpNorm
      (adjointExt K T (a n) (h n) (t n) τ g - freeAdjoint (h n) (t n) τ g)
      (4/3) volume) atTop (𝓝 0)

def pairing (Ω : Set Plane) (u φ : Field) : ℝ :=
  ∫ y, inner ℝ (u y) (φ y) ∂dx Ω

/-- The time set is the full line or an open half-line ending at the
terminal time. The drive is a continuous Stieltjes function so that its
measure includes singular continuous accelerations. -/
structure Trajectory where
  a : ℝ
  h : StieltjesFunction ℝ
  I : Set ℝ
  v : Flow
  F : Stress
  lam : ℝ

namespace Trajectory

def z (P : Trajectory) (E : Field) (s : ℝ) : Field := P.v s + (P.lam * P.h s) • E
def X (P : Trajectory) (K : Set Plane) := ⨆ t ∈ P.I, sizeX (exterior K P.a) (P.v t)
def Z (P : Trajectory) (K : Set Plane) := ⨆ t ∈ P.I, sizeZ (exterior K P.a) (P.F t)
def localSix (P : Trajectory) (K : Set Plane) (t : ℝ) :=
  eLpNorm (P.v t) 6 (dx (near (exterior K P.a)))
def α (P : Trajectory) (K : Set Plane) := ⨆ t ∈ P.I, P.localSix K t
def outer (P : Trajectory) (t : ℝ) :=
  eLpNorm (fun y => wake y * ‖P.v t y‖) ⊤ (dx far)
def annulus (P : Trajectory) (t : ℝ) :=
  ⨆ s ∈ P.I ∩ Iic t, eLpNorm (P.v s) 6 (dx {y | radius y ∈ Ioo 1 (3/2)})

def Admissible (P : Trajectory) : Prop :=
  (P.I = univ ∨ ∃ t, P.I = Iio t) ∧
  ((∀ t, P.h t = 1) ∨ ∃ b, Start (fun t => P.h (t+b)) ∧
    ∀ t ∈ P.I ∩ Iic b, P.v t = 0 ∧ P.F t = 0)

/-- Equation (9), tested against compact spatial tests. -/
def Duhamel (P : Trajectory) (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ s ∈ P.I, ∀ t ∈ P.I, s < t → ∀ φ : Field, SmoothTest (exterior K P.a) φ →
    let L := fun u => pairing (exterior K P.a) u φ
    let f := fun r => L (T.divergence P.a P.h t r (P.F r) +
      T.projected P.a P.h t r ((P.lam * P.h r ^ 2) • Dx 0 E - (P.lam * P.h r) • lap E))
    let g := fun r => L (T.projected P.a P.h t r (P.lam • E))
    IntegrableOn f (Ioo s t) ∧ IntegrableOn g (Ioo s t) P.h.measure ∧
    L (P.z E t) = L (T.forward P.a P.h t s (P.z E s)) +
      (∫ r in Ioo s t, f r) + ∫ r in Ioo s t, g r ∂P.h.measure

def Solution (P : Trajectory) (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  P.a ∈ Ioc (0:ℝ) (1/4) ∧ P.lam ∈ Icc (0:ℝ) 1 ∧ P.Admissible ∧
  AEStronglyMeasurable (Function.uncurry P.v) ((volume.restrict P.I).prod (dx (exterior K P.a))) ∧
  AEStronglyMeasurable (Function.uncurry P.F) ((volume.restrict P.I).prod (dx (exterior K P.a))) ∧
  (∀ t ∈ P.I, Solenoidal (exterior K P.a) (P.z E t)) ∧
  (⨆ t ∈ P.I, eLpNorm (P.v t) 4 (dx (exterior K P.a))) < ⊤ ∧
  P.Z K < ⊤ ∧ P.Duhamel K T E

end Trajectory

def FarEstimate (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Trajectory, P.Solution K T E → ∀ t ∈ P.I,
    P.outer t ≤ ENNReal.ofReal C * (P.annulus t + P.Z K)

def CompactEstimate (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ P : ℕ → Trajectory, (∀ n, (P n).Solution K T E) →
    Tendsto (fun n => (P n).a) atTop (𝓝[>] 0) →
    (∃ M : ℝ, ∀ n, (P n).X K ≤ ENNReal.ofReal M) →
    Tendsto (fun n => (P n).Z K) atTop (𝓝 0) →
    ∀ t : ℕ → ℝ, (∀ n, t n ∈ (P n).I) →
      Tendsto (fun n => (P n).localSix K (t n)) atTop (𝓝 0)

def LinearEstimate (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∃ (a₁ C : ℝ) (ε₁ : ℝ → ℝ), 0 < a₁ ∧ 0 < C ∧ (∀ a, 0 ≤ ε₁ a) ∧
    Tendsto ε₁ (𝓝[>] 0) (𝓝 0) ∧
    ∀ P : Trajectory, P.Solution K T E → P.a ≤ a₁ →
      P.X K ≤ ENNReal.ofReal C * (P.Z K + ENNReal.ofReal P.lam) ∧
      (P.Z K = 0 → P.X K ≤ ENNReal.ofReal (ε₁ P.a))

end Finn
