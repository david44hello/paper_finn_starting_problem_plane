-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Statement
public import Finn.RemoteDisc

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-- The local and far parts of the integral in Lemma 9. -/
def localMass (Ω : Set Plane) (z : Flow) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, eLpNorm (z t) 2 (dx (near Ω)) ^ 2

def wakeMass (z : Flow) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, ∫⁻ y in far, ENNReal.ofReal (((wake y)^2)⁻¹ * ‖z t y‖^2)

def inputMass (Ω : Set Plane) (z₀ : Field) (f : Stress) (T : ℝ) : ℝ≥0∞ :=
  eLpNorm z₀ 2 (dx Ω)^2 +
    ∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (matrixSize (f t y) ^ 2) ∂dx Ω

structure EnergyData where
  a : ℝ
  h : ℝ → ℝ
  T : ℝ
  z₀ : Field
  z : Flow
  f : Stress

namespace EnergyData

def Valid (P : EnergyData) (K : Set Plane) : Prop :=
  let Ω := exterior K P.a
  P.a ∈ Ioc (0:ℝ) (1/4) ∧ Start P.h ∧ 0 < P.T ∧ Datum Ω P.z₀ ∧
  MemLp (Function.uncurry P.f) 2 ((volume.restrict (Ioo 0 P.T)).prod (dx Ω)) ∧
  EnergyClass Ω P.z P.T ∧ (P.z 0 =ᵐ[dx Ω] P.z₀) ∧
  (∀ t ∈ Icc 0 P.T, Solenoidal Ω (P.z t)) ∧
  (∀ v : Field, MemLp v 2 (dx Ω) →
    ContinuousOn (fun t => ∫ y, inner ℝ (P.z t y) (v y) ∂dx Ω) (Icc 0 P.T)) ∧
  Momentum Ω (Ioo 0 P.T) P.h P.z P.f

end EnergyData

def SpaceTimeEstimate (K : Set Plane) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : EnergyData, P.Valid K →
    localMass (exterior K P.a) P.z P.T + wakeMass P.z P.T ≤
      ENNReal.ofReal C * inputMass (exterior K P.a) P.z₀ P.f P.T

end Finn
