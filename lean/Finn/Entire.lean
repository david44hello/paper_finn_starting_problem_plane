-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

def unitDrive : StieltjesFunction ℝ := ⟨fun _ => 1, monotone_const, fun _ => continuousWithinAt_const⟩

def Entire (K : Set Plane) (T : Evolution) (E : Field) (a : ℝ) (v : Flow) : Prop :=
  (whole a unitDrive v (negativeProduct v v) 1).Solution K T E ∧
  ∀ t, AEStronglyMeasurable (v t) volume

def DifferenceLaw (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a u v, Entire K T E a u → Entire K T E a v →
    (whole a unitDrive (u-v) (negativeProduct u u - negativeProduct v v) 0).Solution K T E

def TranslationLaw (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a v, Entire K T E a v → ∀ d : ℝ, Entire K T E a (fun t => v (t+d))

end Finn
