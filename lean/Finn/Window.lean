-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution
public import Finn.WindowStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Window

/-!
# Lemma 2, uniform bounded-time estimates

All three theorems conclude `Finn.Window K T`. They start at different steps
of the proof.

* `window` takes low finite-exponent estimates and the endpoint inequality.
* `window_of_duhamel` also proves the low estimates by Volterra comparison.
* `window_of_stokes` starts with the Stokes estimates and weak identities.

The Helmholtz bound, composition law and duality identities are explicit in
all three versions. The velocity and divergence maps are the ones in T.
-/

variable {K : Set Plane} {T : Evolution} {P : Projection}

/-- Lemma 2 from the low finite estimates, the adjoint gradient estimate,
the uniform Helmholtz bound, the two pairing identities, the evolution law,
and a diagonal Duhamel inequality at l > 2. -/
theorem window (hl : Low K T) (hg : LowGradient K T) (hp : Helmholtz K P)
    (hd : Duality K T P) (hc : Composition K T) (hi : DuhamelTop K T) :
    Finn.Window K T := by
  intro k hk q hq R hr
  have hv (b : Bool) : Estimate K (velocity T b) k q R :=
    extend_top hl hp hd hc hi hk hq (hc.1 b q hq) (velocity_finite T b q)
      (fun _ h => finite_estimate hl hp hd hc b hk hq h) hr
  have hstress : ∃ C : ℝ, 0 < C ∧ (2 ≤ q → Bound K (stress T) k q R C) := by
    by_cases h : 2 ≤ q
    · obtain ⟨C, hC, hs⟩ := extend_top hl hp hd hc hi hk hq (hc.2 q h)
        (stress_finite T q) (fun _ h' => stress_finite_estimate hg hp hd hc hk h h') hr
      exact ⟨C, hC, fun _ => hs⟩
    · exact ⟨1, one_pos, fun h' => (h h').elim⟩
  obtain ⟨A, ha, hA⟩ := hv false
  obtain ⟨B, _, hB⟩ := hv true
  obtain ⟨C, _, hC⟩ := hstress
  let M := max A (max B C)
  have h1 : A ≤ M := le_max_left _ _
  have h2 : B ≤ M := le_max_of_le_right (le_max_left _ _)
  have h3 : C ≤ M := le_max_of_le_right (le_max_right _ _)
  refine ⟨M, ha.trans_le h1, ?_⟩
  intro a has v hv s t ht
  constructor
  · intro f hf hs
    refine ⟨hA.mono h1 a has v hv s t ht f ⟨hf, hs⟩, ?_⟩
    have hts : -s - -t = t-s := by ring
    have h := hB.mono h2 a has v hv (-t) (-s) (by rwa [hts]) f ⟨hf, hs⟩
    simpa only [velocity, flow, ite_true, neg_neg, hts] using h
  · intro h F hf
    exact (hC h).mono h3 a has v hv s t ht F hf

/-- A second form of Lemma 2, starting before the Volterra comparison. -/
theorem window_of_duhamel (hw : WeightedGradient K T) (hl : DuhamelLow K T)
    (hp : Helmholtz K P) (hd : Duality K T P) (hc : Composition K T) (hi : DuhamelTop K T) :
    Finn.Window K T :=
  window (low_of_duhamel hw hl) (gradient_of_duhamel hw hl) hp hd hc hi

/-- Lemma 2, with both Duhamel inequalities and the scalar Volterra step proved.
The estimates assumed uniform in the obstacle scale are only (ds) for zero
drift and the Helmholtz projection bound. -/
theorem window_of_stokes (hs : Stokes K T) (hp : Helmholtz K P) (hc : Composition K T)
    (hd : Duality K T P) (hw : WeightedGradient K T) (hf : Formulas K T P) :
    Finn.Window K T := by
  have hlow := duhamelLow hs hp hc hw hf
  have hl := low_of_duhamel hw hlow
  have hg := gradient_of_duhamel hw hlow
  exact window hl hg hp hd hc (duhamelTop hs hp hc hd hl hg hf)

/-- Expose the adjoint gradient bound separately for later pairing arguments.
It is already available before using the duality identities. -/
theorem gradient_of_stokes (hs : Stokes K T) (hp : Helmholtz K P) (hc : Composition K T)
    (hw : WeightedGradient K T) (hf : Formulas K T P) : LowGradient K T :=
  gradient_of_duhamel hw (duhamelLow hs hp hc hw hf)

end Finn.Window
