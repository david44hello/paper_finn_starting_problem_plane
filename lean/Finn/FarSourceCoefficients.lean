-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceForce

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Interface for the whole-plane representation and its convolution estimates. -/

/-- Spatial coefficient fields, in the index order of positiveBalance. -/
structure Coefficients where
  error : ℝ → Scalar
  first : Fin 2 → ℝ → Scalar
  second : Fin 2 → Fin 2 → ℝ → Scalar
  force : Stress

def coefficients (ζ ρ : Scalar) (h : Speed) (v : Flow) (F : Stress)
    (ψ : ℝ → Scalar) (B : Flow) : Coefficients where
  error := q' ζ ρ v ψ
  first := b₁' ζ ρ h v F ψ B
  second := b₂' ζ ρ v ψ
  force := cutForce ζ F

namespace Coefficients

/-- W paired with the adjoint operator, plus the three positive-order
terms, with the signs used by Vorticity. -/
def balance (c : Coefficients) (h : Speed) (u : Flow) (f : Probe) (x : ST) : ℝ :=
  let s := x.1
  let y := x.2
  let g := slice f s
  curlTerm (u s y) (adj h f s) y - c.error s y * adj h f s y +
    forceTerm (c.force s y) g y - (∑ i, c.first i s y * Dx i g y) +
    ∑ i, ∑ j, c.second i j s y * Dx i (Dx j g) y

/-- Velocity-only terms at every time. -/
structure Kinematic (c : Coefficients) (s : ℝ) (p M : ℝ≥0∞) : Prop where
  error : Bound p (c.error s) M
  zero : ZeroIntegral (c.error s)
  second : ∀ i j, Bound p (c.second i j s) M

/-- Inputs to the four spatial convolutions at a terminal time t.
The primitive enters only the first derivatives. -/
structure Past (c : Coefficients) (t : ℝ) (C A Z : ℝ≥0∞) : Prop where
  velocity : ∀ s ≤ t, c.Kinematic s 3 (C * A)
  first : ∀ᵐ s : ℝ, s ≤ t → ∀ i, Bound 3 (c.first i s) (C * (A + Z))
  near : ∀ s ≤ t, tensorNorm (disk 2) (c.force s) 3 ≤ Z
  far : ∀ s ≤ t, ∀ᵐ y ∂dx Finn.far, ENNReal.ofReal (matrixSize (c.force s y)) ≤
    Z * ENNReal.ofReal ((wake y ^ 2)⁻¹)

variable {c : Coefficients} {t : ℝ} {C A Z : ℝ≥0∞}

theorem Past.first_delay (hc : c.Past t C A Z) :
    ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ∀ i,
      Bound 3 (c.first i (t-τ)) (C * (A + Z)) := by
  have ha := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hc.first
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem measurableSet_Ioi] with τ hτ h
  exact hτ (sub_le_self _ (mem_Ioi.mp h).le)

theorem Past.second_delay (hc : c.Past t C A Z) {τ : ℝ} (hτ : 0 ≤ τ) (i j : Fin 2) :
    Bound 3 (c.second i j (t-τ)) (C * A) :=
  (hc.velocity _ (sub_le_self _ hτ)).second i j

theorem Past.error_mass (hc : c.Past t C A Z) :
    (∫⁻ y, ‖c.error t y‖ₑ) ≤ factor 1 3 * (C * A) :=
  (hc.velocity t le_rfl).error.mass (by norm_num)

/-- Absolute spatial masses after summing over the two and four indices.
No kernel estimates enter here. -/
theorem Past.masses (hc : c.Past t C A Z) :
    ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)),
      (∑ i, ∫⁻ y, ‖c.first i (t-τ) y‖ₑ) ≤ 2 * (factor 1 3 * (C * (A + Z))) ∧
      (∑ i, ∑ j, ∫⁻ y, ‖c.second i j (t-τ) y‖ₑ) ≤ 4 * (factor 1 3 * (C * A)) := by
  filter_upwards [hc.first_delay, ae_restrict_mem measurableSet_Ioi] with τ hτ h
  constructor
  · refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (hτ i).mass (by norm_num)).trans_eq ?_
    simp [two_mul]
  · refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        (hc.second_delay (mem_Ioi.mp h).le i j).mass (by norm_num)).trans_eq ?_
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc]
    simp [two_mul]

end Coefficients

variable {K : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
  {I : Set ℝ} {ζ ρ : Scalar} {h : Speed} {v B : Flow} {F : Stress}
  {ψ : ℝ → Scalar} {t : ℝ} {C : ℝ≥0∞}

theorem Equations.tested (he : Equations I ζ ρ h v F ψ B) (f : Probe) (hf : ScalarTest I f) :
    IteratedZero ((coefficients ζ ρ h v F ψ B).balance h (cutVelocity ζ v ψ) f) :=
  he.positive f hf

theorem annulus_le (P : Trajectory) {s : ℝ} (hs : s ∈ P.I) (hst : s ≤ t) :
    velocityNorm 6 P.v s ≤ P.annulus t :=
  le_biSup (velocityNorm 6 P.v) (show s ∈ P.I ∩ Iic t from ⟨hs,hst⟩)

theorem System.past (hs : System P.I ζ ρ P.h P.v P.F ψ B 3 6 C)
    (hK : Body K) (hp : P.Solution K T E) (ht : t ∈ P.I) :
    (coefficients ζ ρ P.h P.v P.F ψ B).Past t C (P.annulus t) (P.Z K) := by
  have hi (s : ℝ) (hst : s ≤ t) : s ∈ P.I := by
    rcases hst.eq_or_lt with rfl | h
    · exact ht
    exact Tested.earlier hp.2.2.1 ht h
  refine ⟨?_, ?_, fun s h => masked_near hs.mask hK hp (hi s h),
    fun s h => masked_far hs.mask K (hi s h)⟩
  · intro s h
    have ha := (hs.velocity s (hi s h)).weaken (mul_le_mul_right (annulus_le P (hi s h) h) C)
    exact ⟨ha.error, ha.meanZero, ha.second⟩
  filter_upwards [hs.stress] with s hf
  intro h i
  exact ((hf (hi s h)).first i).weaken (mul_le_mul_right
    (add_le_add (annulus_le P (hi s h) h) (tensor_le hK hp (hi s h))) C)

end Finn.FarSource
