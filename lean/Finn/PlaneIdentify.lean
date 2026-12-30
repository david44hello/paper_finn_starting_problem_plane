-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneBase
public import Finn.PlaneEnergy
public import Finn.PlaneKernel
public import Finn.PlaneLinear

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Finn.PlaneIdentify

open FarSource Vorticity Finn.Representation

/-! The scalar tests of the two whole-plane velocity formulas. The drift is
included in the center of each spatial kernel, leaving the same source test
for finite delay and for evolution from time zero. -/

variable {I : Set ℝ} {T t r : ℝ} {h : Speed} {w : Flow} {c : Coefficients} {g : Scalar}

private theorem combine {a : Fin 2 → ST → ℝ} {b : Fin 2 → Fin 2 → ST → ℝ} {d : ST → ℝ}
    (ha : ∀ i, Integrable (a i) (cylinder r))
    (hb : ∀ i j, Integrable (b i j) (cylinder r)) (hd : Integrable d (cylinder r)) :
    Integrable (fun p => d p + (∑ i, a i p) + ∑ i, ∑ j, b i j p) (cylinder r) ∧
    (∫ τ in Ioo 0 r, ∫ z, d (τ,z) + (∑ i, a i (τ,z)) + ∑ i, ∑ j, b i j (τ,z)) =
      (∫ τ in Ioo 0 r, ∫ z, d (τ,z)) + (∑ i, ∫ τ in Ioo 0 r, ∫ z, a i (τ,z)) +
        ∑ i, ∑ j, ∫ τ in Ioo 0 r, ∫ z, b i j (τ,z) := by
  have h₁ := (ha 0).add (ha 1)
  have h₂ (i) := (hb i 0).add (hb i 1)
  simp only [Fin.sum_univ_two]
  refine ⟨(hd.add h₁).add ((h₂ 0).add (h₂ 1)), ?_⟩
  refine (integral_integral_add (hd.add h₁) ((h₂ 0).add (h₂ 1))).trans ?_
  rw [integral_integral_add' hd h₁, integral_integral_add' (h₂ 0) (h₂ 1),
    integral_integral_add' (ha 0) (ha 1), integral_integral_add' (hb 0 0) (hb 0 1),
    integral_integral_add' (hb 1 0) (hb 1 1)]

/-- Absolute integrability of both scalar tests and the curl formula at a
finite delay. The source is integrated on the full lag-space product. -/
theorem linear_curl_test (hd : WholeLinear.Data I h w c) (ht : t ∈ I) (hr : 0 < r)
    (hg : SmoothTest univ g) :
    Integrable (fun z => ∫ y, curlTerm
      (Adjoint.heatDensity r (y - (z + (distance h t r,0))) • w (t-r) z) g y) ∧
    Integrable (Function.uncurry (PlaneEnergy.sourceTest h c t g)) (cylinder r) ∧
    (∫ y, curlTerm (PlaneLinear.rhs h w c t r y) g y) =
      (∫ z, ∫ y, curlTerm
        (Adjoint.heatDensity r (y - (z + (distance h t r,0))) • w (t-r) z) g y) +
      ∫ τ in Ioo 0 r, ∫ z, PlaneEnergy.sourceTest h c t g τ z := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := PlaneLinear.rhs_pairing_integrable hd ht hr
    (PlaneBase.test_rotated hg)
  obtain ⟨hi,he⟩ := combine h₁ h₂ h₃
  rw [PlaneLinear.rhs_curl hd ht hr hg]
  unfold Function.uncurry
  simp only [PlaneEnergy.sourceTest, curlTerm_eq]
  refine ⟨h₀, hi, ?_⟩
  rw [he]
  abel

theorem linear_curl (hd : WholeLinear.Data I h w c) (ht : t ∈ I) (hr : 0 < r)
    (hg : SmoothTest univ g) :
    (∫ y, curlTerm (PlaneLinear.rhs h w c t r y) g y) =
      (∫ z, ∫ y, curlTerm
        (Adjoint.heatDensity r (y - (z + (distance h t r,0))) • w (t-r) z) g y) +
      ∫ τ in Ioo 0 r, ∫ z, PlaneEnergy.sourceTest h c t g τ z :=
  (linear_curl_test hd ht hr hg).2.2

open PlaneBase

private theorem gradient_zero {u : Field} (hu : Solenoidal univ u) (hg : SmoothTest univ g) :
    (∫ y, inner ℝ (u y) (gradient g y)) = 0 := by
  simpa only [dot_gradient, dx, Measure.restrict_univ] using hu g hg

open Adjoint in
private theorem integrable_heat_four {u : Field} (hu : MemLp u 4 volume) (hr : 0 < r)
    (x : Plane) : Integrable (fun z => heatDensity r (x-z) • u z) := by
  have : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hi : Integrable (heatDensity r) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity hr]; exact one_ne_zero)
  have mp := Measure.measurePreserving_sub_left volume x
  have hk := (Extension.heatDensity_memLp hr).comp_measurePreserving mp
  have hs := hk.norm.integrable_mul (hu.norm.mul (r := 2) hu.norm)
  refine ((mp.integrable_comp_of_integrable hi).norm.add hs).mono'
    (hk.aestronglyMeasurable.smul hu.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  change ‖heatDensity r (x-z) • u z‖ ≤
    ‖heatDensity r (x-z)‖ + ‖heatDensity r (x-z)‖ * (‖u z‖ * ‖u z‖)
  rw [norm_smul, ← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u z‖ - 1)]) (norm_nonneg _)

private theorem linear_heat_gradient (hd : WholeLinear.Data I h w c) (ht : t ∈ I)
    (hr : 0 < r) (hg : SmoothTest univ g) :
    (∫ z, ∫ y, inner ℝ
      (Adjoint.heatDensity r (y - (z + (distance h t r,0))) • w (t-r) z) (gradient g y)) = 0 := by
  have : ENNReal.HolderTriple 4 (4/3) 1 := Tested.conjugate
  obtain ⟨hu,hs⟩ := hd.velocity (t-r) (PlaneLinear.past_mem hd ht (sub_le_self t hr.le))
  have hp : Solenoidal univ (WholeLinear.propagated h w t r) :=
    PlaneBase.solenoidal (q := 4/3) hu hs hr (integrable_heat_four hu hr) (distance h t r,0)
  have hv := test_gradient hg
  have he := (PlaneLinear.gaussian_absolute hd ht hr).fubini
    (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1)
  refine Eq.trans ?_ (gradient_zero hp hg)
  simp_rw [← PlaneLinear.gaussian_eq]
  exact he.symm

private theorem energy_heat_gradient (hd : WholeEnergy.Data T h w c) (ht : t ∈ Ioo 0 T)
    (hc : PlaneEnergy.Convergence T h w c t) (hg : SmoothTest univ g) :
    (∫ z, PlaneEnergy.heatPair h w t (gradient g) z) = 0 := by
  obtain ⟨hu,hs⟩ := hd.velocity 0 ⟨le_rfl,hd.positive.le⟩
  have hp : Solenoidal univ (Extension.propagated h (w 0) t) :=
    PlaneBase.solenoidal (q := 2) hu hs ht.1 (Extension.integrable_heat hu ht.1)
      (ShiftDrift.primitive (ShiftDrift.extendOne h) t,0)
  have hv := test_gradient hg
  have he := hc.paired_heat (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1)
  exact he.eq.symm.trans (gradient_zero hp hg)

private theorem gradient_first (hg : SmoothTest univ g) (τ : ℝ) (z : Plane) (i : Fin 2) :
    (∫ y, inner ℝ (Oseen.first i τ (y-z)) (gradient g y)) = 0 :=
  gradient_zero (PlaneKernel.solenoidal_first τ z i) hg

private theorem gradient_second (hg : SmoothTest univ g) (τ : ℝ) (z : Plane) (i j : Fin 2) :
    (∫ y, inner ℝ (Oseen.second i j τ (y-z)) (gradient g y)) = 0 :=
  gradient_zero (PlaneKernel.solenoidal_second τ z i j) hg

private theorem gradient_divergence (hg : SmoothTest univ g) (τ : ℝ) (z : Plane) (F : Tensor) :
    (∫ y, inner ℝ (Oseen.divergence τ (y-z) F) (gradient g y)) = 0 :=
  gradient_zero (PlaneKernel.solenoidal_divergence τ z F) hg

/-- Each source kernel annihilates gradients at every fixed lag and center.
The heat term vanishes after pairing with the earlier velocity. -/
theorem linear_solenoidal (hd : WholeLinear.Data I h w c) (ht : t ∈ I) (hr : 0 < r) :
    Solenoidal univ (PlaneLinear.rhs h w c t r) := by
  intro g hg
  rw [dx, Measure.restrict_univ]
  simp_rw [← dot_gradient]
  rw [PlaneLinear.rhs_pairing hd ht hr (test_gradient hg), linear_heat_gradient hd ht hr hg]
  simp only [gradient_first hg, gradient_second hg, gradient_divergence hg, mul_zero,
    integral_zero, Finset.sum_const_zero, add_zero]

theorem energy_solenoidal (hd : WholeEnergy.Data T h w c) (ht : t ∈ Ioo 0 T)
    (hc : PlaneEnergy.Convergence T h w c t) :
    Solenoidal univ (PlaneEnergy.rhs T h w c t) := by
  intro g hg
  have hv := test_gradient hg
  have he := hc.pair_rhs hd.start (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1)
  rw [dx, Measure.restrict_univ]
  simp_rw [← dot_gradient]
  rw [he.2.2, energy_heat_gradient hd ht hc hg]
  simp only [PlaneEnergy.sourcePair, PlaneEnergy.stress, EnergyVector.integrand, sub_sub,
    real_inner_smul_left, integral_const_mul, gradient_first hg, gradient_second hg,
    gradient_divergence hg, mul_zero, integral_zero, Finset.sum_const_zero, add_zero]

end Finn.PlaneIdentify
