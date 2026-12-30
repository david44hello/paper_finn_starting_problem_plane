-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Finn.Cutoff

/-- Spatial estimates for the logarithmic cutoff in the proof of Lemma 3.
The same constant controls every partial, including mixed second partials. -/
structure Good (a C : ℝ) (χ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  inner_le : ∀ y, radius y ≤ a → χ y = 0
  outer : ∀ y, Real.sqrt a ≤ radius y → χ y = 1
  range : ∀ y, χ y ∈ Icc (0 : ℝ) 1
  first : ∀ i y, a ≤ radius y → radius y ≤ Real.sqrt a →
    |Dx i χ y| ≤ C / (radius y * Real.log (1 / a))
  second : ∀ i j y, a ≤ radius y → radius y ≤ Real.sqrt a →
    |Dx i (Dx j χ) y| ≤ C / (radius y ^ 2 * Real.log (1 / a))
  first_zero : ∀ i y, ¬ (a ≤ radius y ∧ radius y ≤ Real.sqrt a) → Dx i χ y = 0
  second_zero : ∀ i j y, ¬ (a ≤ radius y ∧ radius y ≤ Real.sqrt a) →
    Dx i (Dx j χ) y = 0

theorem Good.inner {a C : ℝ} {χ : Plane → ℝ} (h : Good a C χ) :
    ∀ y ∈ disk a, χ y = 0 :=
  fun y hy => h.inner_le y (le_of_lt hy)

/-- Uniformity in the shrinking obstacle radius, proved in `Finn.CutoffProof`. -/
def ExistsGood : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ χ : Plane → ℝ, Good a C χ

end Finn.Cutoff
