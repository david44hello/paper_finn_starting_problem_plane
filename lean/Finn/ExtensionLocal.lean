-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Split
public import Finn.Minkowski

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

open DiscBounds

/-! ## Lemma 9. The local radial term and the two annular sources

The coefficients in the pointwise bounds below depend on physical time.
We take their L² norms here, extending the profiles by zero in time before
applying Minkowski to the causal convolution.
-/

def annulus (Ω : Set Plane) := Ω ∩ {y | radius y ∈ Ioo 1 (3/2)}

/-- The velocity on the annulus at each time. -/
def annulusNorm (K : Set Plane) (P : EnergyData) : ℝ → ℝ≥0∞ :=
  (Ioo 0 P.T).indicator (fun t => eLpNorm (P.z t) 2 (dx (annulus (exterior K P.a))))

/-- The Euclidean matrix L² norm of f on the fluid, extended by zero in time. -/
def forceNorm (K : Set Plane) (P : EnergyData) : ℝ → ℝ≥0∞ :=
  (Ioo 0 P.T).indicator (fun t =>
    (∫⁻ y, ENNReal.ofReal (matrixSize (P.f t y) ^ 2) ∂dx (exterior K P.a)) ^ (1 / 2 : ℝ))

/-- The time profile controlling b' in the cutoff formula. -/
def profile (K : Set Plane) (P : EnergyData) := annulusNorm K P + forceNorm K P

/-- Both orders of the separated annular kernel before integration in τ. -/
def annular (j : ℕ) (y : Plane) (τ : ℝ) : ℝ≥0∞ :=
  ⨆ z ∈ {z : Plane | radius z ≤ 2 ∧ 1/2 ≤ radius (y-z)},
    ENNReal.ofReal ((bracket (y-z) τ ^ (2+j))⁻¹)

def kernel (y : Plane) (τ : ℝ) : ℝ≥0∞ := annular 0 y τ + annular 1 y τ

def causal (k g : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Ioi (0 : ℝ), k τ * g (t - τ)

theorem measurable_annular (j : ℕ) (y : Plane) : Measurable (annular j y) :=
  TimeKernel.measurable_iSup_bracket y _ (2+j)

theorem kernel_integral (y : Plane) :
    (∫⁻ τ in Ioi (0 : ℝ), kernel y τ) = Far.annularKernel 0 y + Far.annularKernel 1 y :=
  lintegral_add_left (measurable_annular 0 y) _

variable {K : Set Plane} {P : EnergyData}

theorem measurable_annulusNorm (hP : P.Valid K) : AEMeasurable (annulusNorm K P) volume := by
  let Ω := exterior K P.a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have : SFinite (dx (annulus Ω)) := by unfold dx; infer_instance
  have hz := hP.2.2.2.2.2.1.1
  have hm : AEStronglyMeasurable (Function.uncurry P.z)
      ((volume.restrict (Ioo 0 P.T)).prod (dx (annulus Ω))) :=
    hz.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono_set volume inter_subset_left))
  apply (aemeasurable_indicator_iff measurableSet_Ioo).mpr
  have hi : AEMeasurable (fun t => (∫⁻ y, ‖P.z t y‖ₑ ^ 2 ∂dx (annulus Ω)) ^ (1 / 2 : ℝ))
      (volume.restrict (Ioo 0 P.T)) :=
    (hm.eNorm.pow_const (2 : ℕ)).lintegral_prod_right'.pow_const _
  refine hi.congr ?_
  filter_upwards [hm.prodMk_left] with t ht
  have e := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num) ht
  simpa [Ω, Function.uncurry] using e.symm

theorem measurable_forceNorm (hP : P.Valid K) : AEMeasurable (forceNorm K P) volume := by
  have : SFinite (dx (exterior K P.a)) := by unfold dx; infer_instance
  have hi := Disc.integrable_matrixSize_sq hP.2.2.2.2.1
  apply (aemeasurable_indicator_iff measurableSet_Ioo).mpr
  exact hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal.lintegral_prod_right'.pow_const _

private theorem square_indicator {s : Set ℝ} (hs : MeasurableSet s) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t, (s.indicator g t) ^ 2) = ∫⁻ t in s, g t ^ 2 := by
  rw [← lintegral_indicator hs]
  exact lintegral_congr fun t => by by_cases ht : t ∈ s <;> simp [ht]

theorem annulusNorm_sq_le (K : Set Plane) (P : EnergyData) :
    (∫⁻ t, annulusNorm K P t ^ 2) ≤ localMass (exterior K P.a) P.z P.T := by
  have hsub : annulus (exterior K P.a) ⊆ near (exterior K P.a) :=
    fun _ hy => ⟨hy.1, hy.2.2.trans (by norm_num)⟩
  rw [annulusNorm, square_indicator measurableSet_Ioo]
  exact lintegral_mono fun t => pow_le_pow_left
    (eLpNorm_mono_measure (P.z t) (Measure.restrict_mono_set volume hsub)) 2

theorem forceNorm_sq_le (K : Set Plane) (P : EnergyData) :
    (∫⁻ t, forceNorm K P t ^ 2) ≤ Split.budget K P := by
  rw [forceNorm, square_indicator measurableSet_Ioo]
  simp_rw [one_div, ← ENNReal.rpow_two (_ ^ (2 : ℝ)⁻¹),
    ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  exact le_add_self

theorem profile_le (hP : P.Valid K) :
    (∫⁻ t, profile K P t ^ 2) ^ (1 / 2 : ℝ) ≤ Split.size K P := by
  have h := ENNReal.lintegral_Lp_add_le (measurable_annulusNorm hP) (measurable_forceNorm hP)
    (by norm_num : (1 : ℝ) ≤ 2)
  simp only [ENNReal.rpow_two] at h
  exact h.trans (add_le_add (ENNReal.rpow_le_rpow (annulusNorm_sq_le K P) (by norm_num))
    (ENNReal.rpow_le_rpow (forceNorm_sq_le K P) (by norm_num)))

variable {k g : ℝ → ℝ≥0∞}

/-- L¹-L² Young inequality, both for time delays and for spatial heat
convolution. Only the output measure needs translation invariance. -/
theorem convolution_two {X : Type*} [MeasurableSpace X] [AddCommGroup X]
    [MeasurableAdd X] [MeasurableSub₂ X] (μ ν : Measure X) [SFinite μ] [SFinite ν]
    [ν.IsAddRightInvariant] {k g : X → ℝ≥0∞} (hk : Measurable k) (hg : Measurable g) :
    (∫⁻ t, (∫⁻ τ, k τ * g (t - τ) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤
      (∫⁻ τ, k τ ∂μ) * (∫⁻ t, g t ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  let F := fun τ t => k τ * g (t - τ)
  have hm : Measurable (Function.uncurry F) :=
    (hk.comp measurable_fst).mul (hg.comp (measurable_snd.sub measurable_fst))
  refine (Minkowski.integral_le μ ν F hm).trans_eq ?_
  rw [← lintegral_mul_const _ hk]
  refine lintegral_congr fun τ => ?_
  have hshift : Measurable (fun t => g (t - τ) ^ 2) :=
    (hg.comp (measurable_id.sub measurable_const)).pow_const _
  simp only [F, mul_pow]
  rw [lintegral_const_mul _ hshift, lintegral_sub_right_eq_self (fun t => g t ^ 2) τ,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two (k τ),
    one_div, ENNReal.rpow_rpow_inv (by norm_num)]

/-- Causal Young inequality for a time profile defined only a.e. Translation
and reflection preserve null sets for every fixed output time. -/
theorem causal_le (hk : Measurable k) (hg : AEMeasurable g volume) :
    (∫⁻ t, causal k g t ^ 2) ^ (1 / 2 : ℝ) ≤
      (∫⁻ τ in Ioi (0 : ℝ), k τ) * (∫⁻ t, g t ^ 2) ^ (1 / 2 : ℝ) := by
  have he : causal k g = causal k (hg.mk g) := by
    funext t
    refine lintegral_congr_ae ?_
    have ha := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hg.ae_eq_mk
    filter_upwards [ae_restrict_of_ae ha] with τ hτ using congrArg (k τ * ·) hτ
  have hi : (∫⁻ t, g t ^ 2) = ∫⁻ t, hg.mk g t ^ 2 :=
    lintegral_congr_ae (hg.ae_eq_mk.mono fun _ heq => congrArg (· ^ 2) heq)
  rw [he, hi]
  exact convolution_two (volume.restrict (Ioi 0)) volume hk hg.measurable_mk

private theorem timeNorm_le {v : Flow} {T : ℝ} {y : Plane} {A : ℝ≥0∞}
    (hv : Measurable (Function.uncurry v)) (hA : A ≠ ⊤)
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖v t y‖ₑ ≤ A * g t) :
    timeNorm v T y ≤ A * (∫⁻ t, g t ^ 2) ^ (1 / 2 : ℝ) := by
  have hm : Measurable (fun t => v t y) := hv.of_uncurry_right
  have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume.restrict (Ioo 0 T))
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hm.aestronglyMeasurable
  have he' : timeNorm v T y = (∫⁻ t in Ioo 0 T, ‖v t y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa [timeNorm] using he
  rw [he', one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
    ENNReal.rpow_inv_rpow (by norm_num), ← lintegral_const_mul' _ _ (by finiteness)]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioo 0 T) _)
  exact lintegral_mono_ae (h.mono fun t ht => (pow_le_pow_left ht 2).trans_eq (mul_pow _ _ _))

/-- The radial correction V₀ only needs the velocity on A. -/
theorem radial_le {C : ℝ} {v : Flow} {y : Plane} (hv : Measurable (Function.uncurry v))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ‖v t y‖ₑ ≤
      ENNReal.ofReal C * ENNReal.ofReal ((radius y ^ 2)⁻¹) * annulusNorm K P t) :
    timeNorm v P.T y ≤ ENNReal.ofReal C * Split.size K P * ENNReal.ofReal ((radius y ^ 2)⁻¹) := by
  refine (timeNorm_le hv (by finiteness) h).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_left (mul_le_mul_right
    ((ENNReal.rpow_le_rpow (annulusNorm_sq_le K P) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      le_self_add) _) _

/-- The annular part V₁ costs precisely the sum of the time-integrated
separated kernels of orders zero and one. -/
theorem annular_le {C : ℝ} {v : Flow} {y : Plane} (hP : P.Valid K)
    (hv : Measurable (Function.uncurry v))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ‖v t y‖ₑ ≤
      ENNReal.ofReal C * causal (kernel y) (profile K P) t) :
    timeNorm v P.T y ≤ ENNReal.ofReal C * Split.size K P *
      (Far.annularKernel 0 y + Far.annularKernel 1 y) := by
  have hk : Measurable (kernel y) := (measurable_annular 0 y).add (measurable_annular 1 y)
  have hp : AEMeasurable (profile K P) volume :=
    (measurable_annulusNorm hP).add (measurable_forceNorm hP)
  have hy := causal_le hk hp
  rw [kernel_integral] at hy
  refine (timeNorm_le hv ENNReal.ofReal_ne_top h).trans ?_
  rw [mul_assoc, mul_comm (Split.size K P)]
  exact mul_le_mul_right (hy.trans (mul_le_mul_right (profile_le hP) _)) _

end Finn.Extension
