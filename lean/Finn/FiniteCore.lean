-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.GraphVelocity
public import Finn.SpaceTimeProof
public import Finn.LiftMildCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Finite

open EnergyTest EnergyVariational

/-! A finite interval with zero initial data. The dual test functions
may be nonzero at time zero. The scalar time identities below make no
a priori choice of a weakly continuous representative. -/

abbrev Triple := PiLp 2 (fun _ : Fin 3 => Vec)
abbrev Y (Ω : Set Plane) (k : ℝ) := Lp Triple 2 (cylinder Ω k)
def triple (u v w : Vec) : Triple := WithLp.toLp 2 ![u,v,w]
def jet (φ : Flow) (p : ℝ × Plane) : Triple :=
  triple (φ p.1 p.2) (Dx 0 (φ p.1) p.2) (Dx 1 (φ p.1) p.2)
def adj (h : Speed) (φ : Flow) (p : ℝ × Plane) : Triple :=
  triple (deriv (fun s => φ s p.2) p.1 + h p.1 • Dx 0 (φ p.1) p.2) (-Dx 0 (φ p.1) p.2)
    (-Dx 1 (φ p.1) p.2)
def data (b : Flow) (F : Stress) (p : ℝ × Plane) : Triple :=
  triple (-b p.1 p.2) (F p.1 p.2 0) (F p.1 p.2 1)
def join (u : Flow) (G : Stress) (p : ℝ × Plane) : Triple :=
  triple (u p.1 p.2) (G p.1 p.2 0) (G p.1 p.2 1)

open Classical in
def pack (Ω : Set Plane) (k : ℝ) (f : ℝ × Plane → Triple) : Y Ω k :=
  if h : MemLp f 2 (cylinder Ω k) then h.toLp f else 0

def Jets (Ω : Set Plane) (k : ℝ) : Set (Y Ω k) :=
  {x | ∃ φ : Flow, Test Ω (Iio k) φ ∧ x = pack Ω k (jet φ)}

def Riesz (Ω : Set Plane) (k : ℝ) (h : Speed) (b : Flow) (F : Stress) (x : Y Ω k) : Prop :=
  x ∈ closure (Jets Ω k) ∧ ∀ φ, Test Ω (Iio k) φ →
    inner ℝ x (pack Ω k (adj h φ)) = inner ℝ (pack Ω k (data b F)) (pack Ω k (jet φ))

structure Raw (Ω : Set Plane) (k : ℝ) (h : Speed) (b : Flow) (F : Stress)
    (u : Flow) (G : Stress) : Prop where
  vel : MemLp (Function.uncurry u) 2 (cylinder Ω k)
  grad : MemLp (Function.uncurry G) 2 (cylinder Ω k)
  trace : ∀ᵐ s ∂volume.restrict (Ioo 0 k), ZeroTrace Ω (u s) (G s) ∧ Solenoidal Ω (u s)
  weak : ∀ φ, Test Ω (Iio k) φ →
    Integrable (density h u b F φ) (cylinder Ω k) ∧
      (∫ p, density h u b F φ p ∂cylinder Ω k) = 0

def rates (Ω : Set Plane) (b c e : Flow) (v : Field) (D : Force) (s : ℝ) :=
  pairing Ω (b s) v + pairing Ω (c s) (fun y => D y 0) + pairing Ω (e s) (fun y => D y 1)

structure Slices (Ω : Set Plane) (k : ℝ) (u b c e : Flow) (G : Stress) : Prop where
  vel : MemLp (Function.uncurry u) 2 (cylinder Ω k)
  grad : MemLp (Function.uncurry G) 2 (cylinder Ω k)
  trace : ∀ᵐ s ∂volume.restrict (Ioo 0 k), ZeroTrace Ω (u s) (G s) ∧ Solenoidal Ω (u s)
  body : MemLp (Function.uncurry b) 2 (cylinder Ω k)
  left : MemLp (Function.uncurry c) 2 (cylinder Ω k)
  right : MemLp (Function.uncurry e) 2 (cylinder Ω k)
  test : ∀ v, DualMild.Probe Ω v → ∀ᵐ t ∂volume.restrict (Ioo 0 k),
    pairing Ω (u t) v = ∫ s in Ioo 0 t, rates Ω b c e v (Finn.grad v) s

def Common (Ω : Set Plane) (k : ℝ) (u b c e : Flow) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 k), ∀ v D, ZeroTrace Ω v D → Solenoidal Ω v →
    pairing Ω (u t) v = ∫ s in Ioo 0 t, rates Ω b c e v D s

def Bounded (Ω : Set Plane) (k : ℝ) (u : Flow) : Prop :=
  ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 k), eLpNorm (u t) 2 (dx Ω) ≤ M

end Finn.Finite
