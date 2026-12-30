-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Smoothing
public import Finn.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Annulus

open Finn.Geometry

/-! Analytic inputs for the local part of Lemma 6. The evolution is an
abstract tuple of maps. In addition to its norm estimates, one needs the
unforced initial-boundary value problem and its local weak equation.
The two interior estimates below are independent of this evolution.
The compactness argument is proved separately in AnnulusRellich. -/

def DivFreeOn (Ω : Set Plane) (v : Field) : Prop :=
  ∀ φ : Plane → ℝ, SmoothTest Ω φ →
    (∫ y, ∑ i, v y i * Dx i φ y) = 0

/-- Fixed compact solenoidal tests remove pressure. A derivative is
required only at positive lag, with no estimate on time derivatives. -/
structure LocalStokes (Ω : Set Plane) (h : Speed) (s : ℝ) (U : Flow) : Prop where
  div : ∀ r > s, DivFreeOn Ω (U r)
  momentum : ∀ r > s, ∀ g : Field, SmoothTest Ω g → (∀ y, divV g y = 0) →
    HasDerivAt (fun u => pairing univ (U u) g)
      (pairing univ (U r) (lap g) + h r * pairing univ (U r) (Dx 0 g)) r

/-- The homogeneous velocity is extended by zero. The two source terms
here are solely those due to the lift. No stress or compactness hypothesis
enters this single-datum law. -/
structure Homogeneous (K : Set Plane) (T : Evolution) (E : Field)
    (a : ℝ) (h : StieltjesFunction ℝ) (lam s : ℝ) (z₀ : Field) (U : Flow) : Prop where
  mem : ∀ r > s, MemLp (U r) 4 volume
  off : ∀ r > s, ∀ y ∉ exterior K a, U r y = 0
  equation : LocalStokes (exterior K a) h s U
  mild : ∀ r > s, ∀ g : Field, SmoothTest (exterior K a) g →
    let L := fun v => pairing (exterior K a) v g
    let f := fun u => L (T.projected a h r u
      ((lam * h u ^ 2) • Dx 0 E - (lam * h u) • lap E))
    let b := fun u => L (T.projected a h r u (lam • E))
    IntegrableOn f (Ioo s r) ∧ IntegrableOn b (Ioo s r) h.measure ∧
    L (U r + (lam * h r) • E) = L (T.forward a h r s z₀) +
      (∫ u in Ioo s r, f u) + ∫ u in Ioo s r, b u ∂h.measure

def HomogeneousLaw (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : StieltjesFunction ℝ, Continuous h →
    (∀ r, h r ∈ Icc 0 1) → ∀ lam ∈ Icc (0 : ℝ) 1, ∀ (s : ℝ) (z₀ : Field),
    MemLp z₀ 4 (dx (exterior K a)) → Solenoidal (exterior K a) z₀ →
    ∃ U, Homogeneous K T E a h lam s z₀ U

/-- With the sign convention of Geometry.streamVelocity this pairing is
the distributional curl. All spatial tests below are supported inside Ω. -/
def curlTest (v : Field) (φ : Plane → ℝ) : ℝ :=
  pairing univ v (streamVelocity φ)

/-- The heat equation for curl, tested against fixed spatial functions.
The terminal trace is included. The Laplacian commutes with the rotated
gradient, so we write it directly on the vector test. -/
def CurlHeat (Ω : Set Plane) (s t : ℝ) (U : Flow) : Prop :=
  ∀ r ∈ Ioc s t, ∀ φ : Plane → ℝ, SmoothTest Ω φ →
    HasDerivWithinAt (fun u => curlTest (U u) φ)
      (pairing univ (U r) (lap (streamVelocity φ))) (Ioc s t) r

def CurlIs (Ω : Set Plane) (v : Field) (w : Plane → ℝ) : Prop :=
  ∀ φ : Plane → ℝ, SmoothTest Ω φ →
    curlTest v φ = ∫ y, w y * φ y ∂dx Ω

/-- Parabolic interior regularity from a uniform negative Sobolev
bound. The constant may depend on both open sets and the time depth. -/
def InteriorHeat : Prop :=
  ∀ Ω V : Set Plane, IsOpen Ω → IsOpen V → IsCompact (closure V) → closure V ⊆ Ω →
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ≥0∞, M < ⊤ → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (t : ℝ) (U : Flow), CurlHeat Ω (t-δ) t U →
    (∀ r ∈ Ioc (t-δ) t, MemLp (U r) 4 volume) →
    (∀ r ∈ Ioc (t-δ) t, ∀ φ : Plane → ℝ, SmoothTest Ω φ →
      ‖curlTest (U r) φ‖ₑ ≤ M * eLpNorm (streamVelocity φ) (4/3) volume) →
    ∃ w, CurlIs V (U t) w ∧ eLpNorm w ⊤ (dx V) ≤ C

/-- Distributional first derivatives with a common L⁴ bound. -/
def W14 (Ω : Set Plane) (M : ℝ≥0∞) (v : Field) : Prop :=
  MemLp v 4 (dx Ω) ∧ eLpNorm v 4 (dx Ω) ≤ M ∧
  ∀ i : Fin 2, ∃ G : Field, MemLp G 4 (dx Ω) ∧ eLpNorm G 4 (dx Ω) ≤ M ∧
    ∀ g : Field, SmoothTest Ω g → pairing Ω v (Dx i g) = -pairing Ω G g

def InteriorDivCurl : Prop :=
  ∀ Ω V : Set Plane, IsOpen Ω → IsOpen V → IsCompact (closure V) → closure V ⊆ Ω →
    ∀ M : ℝ≥0∞, M < ⊤ → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (v : Field) (w : Plane → ℝ), DivFreeOn Ω v → CurlIs Ω v w →
    eLpNorm v 4 (dx Ω) ≤ M → eLpNorm w 4 (dx Ω) ≤ M → W14 V C v

structure Inputs (K : Set Plane) (T : Evolution) (E : Field) : Prop where
  homogeneous : HomogeneousLaw K T E
  heat : InteriorHeat
  divCurl : InteriorDivCurl

end Finn.Annulus
