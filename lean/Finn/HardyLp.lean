-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HardyBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Finn

open KernelSpace

namespace HardyLp

variable {h : ℝ → ℝ} {L : HeatKernel} {f g : Stress}

/-- For almost every past time the spatial inputs agree almost everywhere.
The same times work for every spatial kernel. -/
private theorem ae_apply (hfg : Function.uncurry f =ᵐ[volume] Function.uncurry g) (t : ℝ) :
    ∀ᵐ s ∂volume.restrict (Iio t), ∀ A : Plane → Tensor →L[ℝ] Vec,
      (fun z => A z (f s z)) =ᵐ[volume] fun z => A z (g s z) := by
  have hs : ∀ᵐ s, f s =ᵐ[volume] g s := Measure.ae_ae_eq_of_ae_eq_uncurry hfg
  filter_upwards [ae_restrict_of_ae hs] with s he A
  exact he.mono fun z hz => congrArg (A z) hz

/-- Changing the stress on a null set leaves the potential equal at every point. -/
theorem potential_congr_ae (hfg : Function.uncurry f =ᵐ[volume] Function.uncurry g) :
    potential h L f = potential h L g := by
  funext t y
  apply integral_congr_ae
  filter_upwards [ae_apply hfg t] with s hs
  exact integral_congr_ae (hs _)

private theorem existsPotential_of_ae (hfg : Function.uncurry f =ᵐ[volume] Function.uncurry g)
    (hf : ExistsPotential h L f) : ExistsPotential h L g := by
  filter_upwards [hf] with t ht
  filter_upwards [ht] with y hy
  refine ⟨?_, Integrable.congr hy.2 ?_⟩
  · filter_upwards [hy.1, ae_apply hfg t] with s hi hs
    exact hi.congr (hs _)
  · filter_upwards [ae_apply hfg t] with s hs
    exact integral_congr_ae (hs _)

/-- Both stages of Bochner integrability depend only on the stress class. -/
theorem existsPotential_congr_ae (hfg : Function.uncurry f =ᵐ[volume] Function.uncurry g) :
    ExistsPotential h L f ↔ ExistsPotential h L g :=
  ⟨existsPotential_of_ae hfg, existsPotential_of_ae hfg.symm⟩

private theorem eLpNorm_sq {E : Type} [NormedAddCommGroup E] {u : ℝ → Plane → E}
    (hu : AEStronglyMeasurable (Function.uncurry u) volume) :
    eLpNorm (Function.uncurry u) 2 volume ^ 2 = ∫⁻ t, ∫⁻ y, ‖u t y‖ₑ ^ 2 := by
  have hsq := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hu
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hsq
  exact hsq.trans (lintegral_prod (μ := volume) (ν := volume) _ (hu.eNorm.pow_const (2 : ℕ)))

private theorem eLpNorm_wake_sq {V : Flow} (hV : Measurable (Function.uncurry V)) :
    eLpNorm (Function.uncurry fun t y => (wake y)⁻¹ • V t y) 2 volume ^ 2 =
      ∫⁻ t, ∫⁻ y, (ENNReal.ofReal ((wake y)⁻¹) * ‖V t y‖ₑ) ^ 2 := by
  have hw : Measurable (fun p : ℝ × Plane => (wake p.2)⁻¹) := by
    unfold wake
    fun_prop
  have hm : Measurable (Function.uncurry fun t y => (wake y)⁻¹ • V t y) := hw.smul hV
  have hn (y : Plane) : 0 ≤ (wake y)⁻¹ :=
    inv_nonneg.mpr (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  rw [eLpNorm_sq hm.aestronglyMeasurable]
  simp only [eNorm_smul, Real.eNorm_eq_ofReal (hn _)]

end HardyLp

/-- Lemma 8 for arbitrary space-time L² stresses. The same constant works for
all admissible speeds and projected kernels with the given bound. -/
theorem lemma8_eLpNorm (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ h, Start h → ∀ L, ProjectedKernelBound L C →
    ∀ f : Stress, MemLp (Function.uncurry f) 2 volume →
      ExistsPotential h L f ∧
      MemLp (Function.uncurry fun t y => (wake y)⁻¹ • potential h L f t y) 2 volume ∧
      eLpNorm (Function.uncurry fun t y => (wake y)⁻¹ • potential h L f t y) 2 volume ≤
        ENNReal.ofReal A * eLpNorm (Function.uncurry f) 2 volume := by
  obtain ⟨B, hB, hbound⟩ := lemma8 C hC
  refine ⟨Real.sqrt B, Real.sqrt_pos.mpr hB, ?_⟩
  intro h hh L hL f hf
  let g : Stress := Function.curry (hf.aemeasurable.mk (Function.uncurry f))
  have hg : Measurable (Function.uncurry g) := hf.aemeasurable.measurable_mk
  have hfg : Function.uncurry f =ᵐ[volume] Function.uncurry g := hf.aemeasurable.ae_eq_mk
  rw [HardyLp.existsPotential_congr_ae hfg, HardyLp.potential_congr_ae hfg,
    eLpNorm_congr_ae hfg]
  have hg₂ := hf.ae_eq hfg
  have hsq := HardyLp.eLpNorm_sq hg₂.aestronglyMeasurable
  have hfin : (∫⁻ t, ∫⁻ y, ‖g t y‖ₑ ^ 2) < ⊤ := by
    rw [← hsq]
    exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hg₂.eLpNorm_ne_top)
  obtain ⟨hex, hest⟩ := hbound h hh L hL g hg hfin
  have hnorm : eLpNorm (Function.uncurry fun t y => (wake y)⁻¹ • potential h L g t y)
      2 volume ≤ ENNReal.ofReal (Real.sqrt B) * eLpNorm (Function.uncurry g) 2 volume := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
      ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt hB.le, hsq, HardyLp.eLpNorm_wake_sq (measurable_potential hh hL.1 hg)]
    exact hest
  exact ⟨hex, (memLp_iff_eLpNorm_of_pos zero_lt_two).mpr
    (hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg₂.eLpNorm_lt_top)), hnorm⟩

end Finn
