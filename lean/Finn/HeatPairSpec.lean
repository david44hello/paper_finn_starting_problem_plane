-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityTest
public import Finn.FreeLiftKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.HeatPair

open Vorticity

/-- Joint measurability on the open time strip, up to a null set. -/
def Joint (s t : ℝ) (F : ℝ → Scalar) : Prop :=
  AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioo s t)).prod volume)

/-- A bounded classical spatial profile with an integrated time equation.
The exceptional times in the forcing estimate are uniform in space. -/
structure Data (s t : ℝ) (h : Speed) (M R : ℝ → Scalar) : Prop where
  lt : s < t
  cont_h : Continuous h
  bound_h : ∀ r, |h r| ≤ 1
  cont : ContinuousOn (Function.uncurry M) (Icc s t ×ˢ (univ : Set Plane))
  smooth : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (M r)
  bound : ∃ C : ℝ, ∀ r ∈ Icc s t, ∀ x, |M r x| ≤ C ∧
    (∀ i, |Dx i (M r) x| ≤ C) ∧ (∀ i j, |Dx j (Dx i (M r)) x| ≤ C)
  joint_dx : ∀ i, Joint s t (fun r => Dx i (M r))
  joint_dxx : ∀ i j, Joint s t (fun r => Dx j (Dx i (M r)))
  joint_R : Joint s t R
  force : ∃ k : ℝ → ℝ, IntegrableOn k (Ioo s t) ∧
    ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ x, |R r x| ≤ k r
  eqn : ∀ a b, s ≤ a → a ≤ b → b ≤ t → ∀ x, M b x - M a x =
    ∫ r in Ioo a b, Δs (M r) x + h r * Dx 0 (M r) x + R r x

def Formula (s t : ℝ) (h : Speed) (M R : ℝ → Scalar) : Prop :=
  M t 0 =
    (∫ x, Adjoint.heatDensity (t-s) (x - (FreeLift.displacement h t s, 0)) * M s x) +
    ∫ r in Ioo s t, ∫ x, Adjoint.heatDensity (t-r)
      (x - (FreeLift.displacement h t r, 0)) * R r x

def Target : Prop :=
  ∀ {s t : ℝ} {h : Speed} {M R : ℝ → Scalar}, Data s t h M R → Formula s t h M R

end Finn.HeatPair
