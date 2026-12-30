-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationBiot

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open Vorticity FarSource

/-! A sufficient vector-valued input for the positive representation.
The kernels are in stationary coordinates. Translation by the actual
displacement is performed only when taking the convolution. -/

structure Kernels where
  first : Fin 2 → ℝ → Plane → Vec
  second : Fin 2 → Fin 2 → ℝ → Plane → Vec
  divergence : ℝ → Plane → Tensor →L[ℝ] Vec

/-- Unshifted kernel estimates. The matrix norm in the third bound is
the Frobenius norm used in the statement of Z. -/
structure Kernels.Bounds (J : Kernels) (C : ℝ≥0∞) : Prop where
  one : 1 ≤ C
  finite : C < ⊤
  first : ∀ i τ, 0 < τ → ∀ w, ‖J.first i τ w‖ₑ ≤
    C * ENNReal.ofReal (((radius w + Real.sqrt τ) ^ 2)⁻¹)
  second : ∀ i j τ, 0 < τ → ∀ w, ‖J.second i j τ w‖ₑ ≤
    C * ENNReal.ofReal (((radius w + Real.sqrt τ) ^ 3)⁻¹)
  divergence : ∀ τ, 0 < τ → ∀ w A, ‖J.divergence τ w A‖ₑ ≤
    C * ENNReal.ofReal (((radius w + Real.sqrt τ) ^ 3)⁻¹) * ‖matrixSize A‖ₑ

def argument (P : Trajectory) (t : ℝ) (y : Plane) (τ : ℝ) (z : Plane) :=
  y - z - (distance P.h t τ,0)

/-- Both Bochner integrals in the representation are required to exist.
This also permits finite truncations of the delay interval. -/
structure Integrates (I : Set ℝ) (Ω : Set Plane) (u : ℝ → Field) (a : Vec) : Prop where
  spatial : ∀ᵐ τ ∂volume.restrict I, Integrable (u τ) (dx Ω)
  temporal : IntegrableOn (fun τ => ∫ z, u τ z ∂dx Ω) I
  value : a = ∫ τ in I, ∫ z, u τ z ∂dx Ω

/-- Vector representation with a common delay interval for the seven
convolutions. For the full representation take I = (0,∞). -/
def Convolutions (K : Set Plane) (P : Trajectory) (c : Coefficients)
    (J : Kernels) (t : ℝ) (y : Plane) (I : Set ℝ) (u : Vec) : Prop :=
  ∃ (a : Fin 2 → Vec) (b : Fin 2 → Fin 2 → Vec) (d : Vec),
    (∀ i, Integrates I univ (fun τ z =>
      c.first i (t-τ) z • J.first i τ (argument P t y τ z)) (a i)) ∧
    (∀ i j, Integrates I univ (fun τ z =>
      c.second i j (t-τ) z • J.second i j τ (argument P t y τ z)) (b i j)) ∧
    Integrates I (exterior K P.a) (fun τ z =>
      J.divergence τ (argument P t y τ z) (c.force (t-τ) z)) d ∧
    u = biot (c.error t) y + (∑ i, a i) + (∑ i, ∑ j, b i j) + d

def VectorFormula (K : Set Plane) (P : Trajectory) (ζ ρ : Scalar) (ψ : ℝ → Scalar)
    (B : Flow) (J : Kernels) : Prop :=
  ∀ t ∈ P.I, ∀ᵐ y ∂dx far,
    Convolutions K P (coefficients ζ ρ P.h P.v P.F ψ B) J t y (Ioi 0) (P.v t y)

variable {K : Set Plane} {P : Trajectory} {ζ ρ : Scalar} {ψ : ℝ → Scalar}
  {B : Flow} {J : Kernels} {S C : ℝ≥0∞} {I : Set ℝ} {t : ℝ} {y : Plane}

theorem Integrates.le {Ω : Set Plane} {u : ℝ → Field} {a : Vec} (ha : Integrates I Ω u a)
    (hi : I ⊆ Ioi (0:ℝ)) (hC : C < ⊤) (n : ℕ) (f : ℝ → Scalar)
    (hu : ∀ τ, 0 < τ → ∀ z, ‖u τ z‖ₑ ≤ C *
      (ENNReal.ofReal (((radius (argument P t y τ z) + Real.sqrt τ) ^ n)⁻¹) *
        ‖f (t-τ) z‖ₑ)) :
    ‖a‖ₑ ≤ C * history P.h t n Ω f y := by
  rw [ha.value, history, ← lintegral_const_mul' _ _ hC.ne]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine le_trans (lintegral_mono' (Measure.restrict_mono_set volume hi) le_rfl) ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [← lintegral_const_mul' _ _ hC.ne]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono (hu τ (mem_Ioi.mp hτ)))

/-- The positive sum before any of the five spatial estimates. -/
def total (K : Set Plane) (P : Trajectory) (c : Coefficients) (t : ℝ) (y : Plane) :=
  localized (c.error t) y +
    (∑ i, history P.h t 2 univ (c.first i) y) +
    (∑ i, ∑ j, history P.h t 3 univ (c.second i j) y) +
    history P.h t 3 (exterior K P.a) (stressSize c.force) y

theorem Convolutions.le {c : Coefficients} {u : Vec} {M : ℝ≥0∞}
    (hu : Convolutions K P c J t y I u) (hi : I ⊆ Ioi (0:ℝ))
    (hj : J.Bounds C) (hy : 2 ≤ radius y)
    (he : Bound 3 (c.error t) M) (hz : ZeroIntegral (c.error t)) :
    ‖u‖ₑ ≤ C * total K P c t y := by
  obtain ⟨a,b,d,ha,hb,hd,rfl⟩ := hu
  have h₁ (i : Fin 2) : ‖a i‖ₑ ≤ C * history P.h t 2 univ (c.first i) y := by
    apply (ha i).le hi hj.finite
    intro τ hτ z
    rw [eNorm_smul, mul_comm, ← mul_assoc]
    exact mul_le_mul_left (hj.first i τ hτ _) _
  have h₂ (i j : Fin 2) : ‖b i j‖ₑ ≤ C * history P.h t 3 univ (c.second i j) y := by
    apply (hb i j).le hi hj.finite
    intro τ hτ z
    rw [eNorm_smul, mul_comm, ← mul_assoc]
    exact mul_le_mul_left (hj.second i j τ hτ _) _
  have hF : ‖d‖ₑ ≤ C * history P.h t 3 (exterior K P.a) (stressSize c.force) y := by
    apply hd.le hi hj.finite
    intro τ hτ z
    rw [← mul_assoc]
    exact hj.divergence τ hτ _ _
  unfold total
  rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ hF)
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (biot_le hy he hz).trans (le_mul_of_one_le_left' hj.one)
    exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h₁ i)
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h₂ i j)

theorem VectorFormula.formula (hv : VectorFormula K P ζ ρ ψ B J)
    (hj : J.Bounds C) (hs : System P.I ζ ρ P.h P.v P.F ψ B 3 6 S) :
    Formula K P ζ ρ ψ B C := by
  intro t ht
  have hfar : MeasurableSet far := measurableSet_le measurable_const continuous_radius.measurable
  filter_upwards [hv t ht, ae_restrict_mem hfar] with y hu hy
  exact hu.le (Subset.refl _) hj hy (hs.velocity t ht).error (hs.velocity t ht).meanZero

end Finn.Representation
