-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyPoint
public import Finn.RepresentationVector
public import Finn.Biot

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.EnergyVector
open Vorticity FarSource Extension
open Finn.Representation (Kernels Integrates biot distance)

/-! Lemma 9. The two localized vector fields have different time dependence.
V₀ uses only the instantaneous mean-zero error. V₁ has six annular terms,
each with the displacement from the source time to the observation time. -/

def integrand (h : Speed) (b : ℝ → Scalar) (k : Flow) (t : ℝ) (y : Plane)
    (τ : ℝ) (z : Plane) : Vec :=
  b (t-τ) z • k τ (y - z - (distance h t τ, 0))

def convolution (h : Speed) (b : ℝ → Scalar) (k : Flow) (t : ℝ) (y : Plane) : Vec :=
  ∫ τ in Ioo 0 t, ∫ z, integrand h b k t y τ z

def annularFlow (h : Speed) (c : Coefficients) (J : Kernels) (t : ℝ) (y : Plane) : Vec :=
  (∑ i, convolution h (c.first i) (J.first i) t y) +
  (∑ i, ∑ j, convolution h (c.second i j) (J.second i j) t y)

/-- Both stages of every finite convolution must be integrable. The
projected forcing and the initial heat flow belong to V₂. -/
def Convolutions (h : Speed) (c : Coefficients) (J : Kernels) (t : ℝ) (y : Plane)
    (v : Vec) : Prop :=
  ∃ (a : Fin 2 → Vec) (d : Fin 2 → Fin 2 → Vec),
    (∀ i, Integrates (Ioo 0 t) univ (integrand h (c.first i) (J.first i) t y) (a i)) ∧
    (∀ i j, Integrates (Ioo 0 t) univ
      (integrand h (c.second i j) (J.second i j) t y) (d i j)) ∧
    v = (∑ i, a i) + (∑ i, ∑ j, d i j)

/-- Finite vector law in the time-first order of an L² representation.
The source system gives integrability of the Biot integral on the far field. -/
def Formula (P : EnergyData) (q : Pieces) (ζ ρ : Scalar) (ψ : ℝ → Scalar)
    (B : Flow) (J : Kernels) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ∀ᵐ y ∂dx far,
    q.V₀ t y = biot (q' ζ ρ P.z ψ t) y ∧
    Convolutions P.h (coefficients ζ ρ P.h P.z P.f ψ B) J t y (q.V₁ t y)

variable {P : EnergyData} {q : Pieces} {ζ ρ : Scalar} {ψ : ℝ → Scalar} {B : Flow}
  {J : Kernels} {c : Coefficients} {S A : ℝ≥0∞} {h : Speed} {t : ℝ} {y : Plane}
  {b : ℝ → Scalar} {k : Flow} {v : Vec} {n : ℕ}

theorem Convolutions.eq (hv : Convolutions h c J t y v) : v = annularFlow h c J t y := by
  obtain ⟨a, d, ha, hd, rfl⟩ := hv
  simp only [annularFlow, convolution, fun i => (ha i).value, fun i j => (hd i j).value,
    dx, Measure.restrict_univ]

/-- The instantaneous integral exists on the entire far region, including
the borderline L² case of the spatial source estimate. -/
theorem biot_integrable (hs : System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 S)
    (ht : t ∈ Ioo 0 P.T) (hy : y ∈ far) :
    Integrable (fun z => q' ζ ρ P.z ψ t z • Finn.Representation.rotInv (y-z)) := by
  have he := hs.velocity t ht
  exact Biot.integrable_far hy he.error.support he.meanZero.1

theorem Formula.eq (hv : Formula P q ζ ρ ψ B J) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ∀ᵐ y ∂dx far,
      q.V₀ t y = biot (q' ζ ρ P.z ψ t) y ∧
      q.V₁ t y = annularFlow P.h (coefficients ζ ρ P.h P.z P.f ψ B) J t y :=
  hv.mono fun _ ht => ht.mono fun _ hy => ⟨hy.1, hy.2.eq⟩

/-- Absolute majorization before taking either Bochner integral. -/
theorem integral_norm_le (hA : A < ⊤)
    (hk : ∀ τ, 0 < τ → ∀ w, ‖k τ w‖ₑ ≤
      A * ENNReal.ofReal (((radius w + Real.sqrt τ) ^ n)⁻¹)) :
    (∫⁻ τ in Ioo 0 t, ∫⁻ z, ‖integrand h b k t y τ z‖ₑ) ≤
      A * EnergyPoint.history h t n b y := by
  rw [EnergyPoint.history, ← lintegral_const_mul' _ _ hA.ne]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [← lintegral_const_mul' _ _ hA.ne]
  refine lintegral_mono fun z => ?_
  rw [integrand, eNorm_smul, mul_comm, ← mul_assoc]
  exact mul_le_mul_left (hk τ hτ.1 _) _

theorem convolution_le (hv : Integrates (Ioo 0 t) univ (integrand h b k t y) v)
    (hA : A < ⊤) (hk : ∀ τ, 0 < τ → ∀ w, ‖k τ w‖ₑ ≤
      A * ENNReal.ofReal (((radius w + Real.sqrt τ) ^ n)⁻¹)) :
    ‖v‖ₑ ≤ A * EnergyPoint.history h t n b y := by
  rw [hv.value, dx, Measure.restrict_univ]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ (integral_norm_le hA hk))
  exact lintegral_mono fun _ => eNorm_integral_le_lintegral_eNorm _

theorem Convolutions.le (hv : Convolutions h c J t y v) (hj : J.Bounds A) :
    ‖v‖ₑ ≤ A * ((∑ i, EnergyPoint.history h t 2 (c.first i) y) +
      (∑ i, ∑ j, EnergyPoint.history h t 3 (c.second i j) y)) := by
  obtain ⟨a, d, ha, hd, rfl⟩ := hv
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      convolution_le (ha i) hj.finite (hj.first i))
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    convolution_le (hd i j) hj.finite (hj.second i j))

theorem Formula.timeFormula (hv : Formula P q ζ ρ ψ B J) (hj : J.Bounds A)
    (hs : System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 S) :
    EnergyPoint.TimeFormula P q ζ ρ ψ B A := by
  filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t ht hti
  filter_upwards [ht, ae_restrict_mem Biot.far_meas] with y hy hyf
  refine ⟨?_, hy.2.le hj⟩
  rw [hy.1]
  have he := hs.velocity t hti
  exact (Biot.far_le hyf he.error.support he.meanZero).trans (le_mul_of_one_le_left' hj.one)

end Finn.EnergyVector
