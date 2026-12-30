-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.InitialPerturb
public import Finn.DualMild
public import Finn.VolterraJointRegular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation

/-! The stress is computed from a trial velocity x. A fixed point of
the linear response then supplies the actual velocity and time traces.
All fixed-point statements are initially for space-time a.e. classes. -/

abbrev slab (Ω : Set Plane) (s t : ℝ) :=
  (volume.restrict (Ioo s t)).prod (dx Ω)

def Loc (Ω : Set Plane) (x : Flow) : Prop :=
  ∀ t > 0, MemLp (Function.uncurry x) 4 (slab Ω 0 t)

def EqTo (Ω : Set Plane) (t : ℝ) (x y : Flow) : Prop :=
  Function.uncurry x =ᵐ[slab Ω 0 t] Function.uncurry y

def N (Ω : Set Plane) (s t : ℝ) (x : Flow) : ℝ≥0∞ :=
  eLpNorm (Function.uncurry x) 4 (slab Ω s t)

structure Response (Ω : Set Plane) (h : Speed) (v : Flow) (f : Field) (R : Flow → Flow) : Prop where
  weak : ∀ x, Loc Ω x → WeakContinuous Ω (R x)
  initial : ∀ x, Loc Ω x → R x 0 =ᵐ[dx Ω] f
  sol : ∀ x, Loc Ω x → ∀ t ≥ 0, Solenoidal Ω (R x t)
  energy : ∀ x, Loc Ω x → ∀ t > 0, EnergyClass Ω (R x) t
  momentum : ∀ x, Loc Ω x → Momentum Ω (Ioi 0) h (R x) (nonlinearStress v x)

def Control (Ω : Set Plane) (v : Flow) (R : Flow → Flow) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 0 ≤ s → s < t →
    ∀ x y, Loc Ω x → Loc Ω y → EqTo Ω s x y →
      N Ω 0 t (R x - R y) ≤
        ENNReal.ofReal C * (N Ω s t v + N Ω s t x + N Ω s t y) * N Ω s t (x-y)

def Prefix (Ω : Set Plane) (R : Flow → Flow) (t : ℝ) (x : Flow) : Prop :=
  Loc Ω x ∧ EqTo Ω t x (R x)

def Bounded (Ω : Set Plane) (R : Flow → Flow) : Prop :=
  ∀ b > 0, ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Ioc 0 b, ∀ x, Prefix Ω R t x → N Ω 0 t x ≤ M

def Unique (Ω : Set Plane) (R : Flow → Flow) : Prop :=
  ∀ t > 0, ∀ x y, Prefix Ω R t x → Prefix Ω R t y → EqTo Ω t x y

def Extend (Ω : Set Plane) (R : Flow → Flow) : Prop :=
  ∀ s ≥ 0, ∀ x, Prefix Ω R s x → ∃ t > s, ∃ y, Prefix Ω R t y

end Finn.Continuation
