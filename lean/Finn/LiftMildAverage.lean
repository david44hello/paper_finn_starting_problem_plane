-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

/-! Averaging a family in L² against a subprobability measure. The mass
estimate is valid with infinite values. The pairing formula includes
integrability and uses square integrability on the product. -/

variable {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
  {μ : Measure A} {ν : Measure X}
  {V : Type} [NormedAddCommGroup V]

def mass (ν : Measure X) (f : X → V) := ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν

theorem sq_norm {f : X → V} (hm : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ 2 = mass ν f := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by finiteness)
    hm, ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  simp_rw [ENNReal.rpow_two]
  rfl

theorem mass_fin {f : X → V} (hf : MemLp f 2 ν) : mass ν f < ⊤ := by
  rw [← sq_norm hf.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hf.eLpNorm_lt_top

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem mem_mass {f : X → V} (hm : Measurable f) (hf : mass ν f < ⊤) : MemLp f 2 ν := by
  rw [← sq_norm hm.aestronglyMeasurable] at hf
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  refine lt_top_iff_ne_top.mpr fun he => ?_
  rw [he] at hf
  norm_num at hf

variable {f : A → X → V}

omit [SecondCountableTopology V] in
theorem mass_prod [SFinite ν] (hm : Measurable (Function.uncurry f)) :
    mass (μ.prod ν) (Function.uncurry f) = ∫⁻ r, mass ν (f r) ∂μ :=
  lintegral_prod _ (hm.eNorm.pow_const (2 : ℕ)).aemeasurable

omit [SecondCountableTopology V] in
theorem mass_prod_le [SFinite ν] (hm : Measurable (Function.uncurry f))
    {C : ℝ≥0∞} (h : ∀ r, mass ν (f r) ≤ C) :
    mass (μ.prod ν) (Function.uncurry f) ≤ C * μ univ := by
  rw [mass_prod hm, ← lintegral_const]
  exact lintegral_mono h

omit [SecondCountableTopology V] in
theorem slice_mass [SFinite ν] (hm : Measurable (Function.uncurry f))
    (h : mass (μ.prod ν) (Function.uncurry f) < ⊤) :
    ∀ᵐ r ∂μ, mass ν (f r) < ⊤ := by
  rw [mass_prod hm] at h
  exact ae_lt_top (hm.eNorm.pow_const (2 : ℕ)).lintegral_prod_right' h.ne

omit [SecondCountableTopology V] in
theorem slice_mass' [SFinite μ] [SFinite ν] (hm : Measurable (Function.uncurry f))
    (h : mass (μ.prod ν) (Function.uncurry f) < ⊤) :
    ∀ᵐ y ∂ν, mass μ (fun r => f r y) < ⊤ := by
  rw [mass, lintegral_prod_symm _ (hm.eNorm.pow_const (2 : ℕ)).aemeasurable] at h
  exact ae_lt_top (hm.eNorm.pow_const (2 : ℕ)).lintegral_prod_left' h.ne

section
variable [NormedSpace ℝ V]

def avg (μ : Measure A) (f : A → X → V) (y : X) := ∫ r, f r y ∂μ

theorem avg_meas [SFinite μ] (hm : Measurable (Function.uncurry f)) :
    Measurable (avg μ f) := hm.stronglyMeasurable.integral_prod_left.measurable

omit [SecondCountableTopology V] in
theorem avg_point (hμ : μ univ ≤ 1) {g : A → V} (hg : Measurable g) :
    ‖∫ r, g r ∂μ‖ₑ ^ 2 ≤ mass μ g := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hg.eNorm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul] at h
  have hu : μ univ ^ (1 / 2 : ℝ) ≤ 1 := ENNReal.rpow_le_one hμ (by norm_num)
  have hb : ‖∫ r, g r ∂μ‖ₑ ≤ mass μ g ^ (1 / 2 : ℝ) :=
    (eNorm_integral_le_lintegral_eNorm _).trans (h.trans (mul_le_of_le_one_right'
      hu))
  have hh := pow_le_pow_left₀ bot_le hb 2
  rwa [← ENNReal.rpow_two (mass μ g ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hh

omit [SecondCountableTopology V] in
theorem avg_mass [SFinite μ] [SFinite ν] (hμ : μ univ ≤ 1)
    (hm : Measurable (Function.uncurry f)) :
    mass ν (avg μ f) ≤ mass (μ.prod ν) (Function.uncurry f) := by
  rw [mass, mass, lintegral_prod_symm _ (hm.eNorm.pow_const (2 : ℕ)).aemeasurable]
  exact lintegral_mono fun _ => avg_point hμ hm.of_uncurry_right

theorem avg_mem [SFinite μ] [SFinite ν] (hμ : μ univ ≤ 1)
    (hm : Measurable (Function.uncurry f)) (hf : mass (μ.prod ν) (Function.uncurry f) < ⊤) :
    MemLp (avg μ f) 2 ν :=
  mem_mass (avg_meas hm) ((avg_mass hμ hm).trans_lt hf)

end

section
variable [InnerProductSpace ℝ V] [CompleteSpace V] [IsFiniteMeasure μ] [SFinite ν]

theorem mean_pair (hm : Measurable (Function.uncurry f))
    (hf : mass (μ.prod ν) (Function.uncurry f) < ⊤)
    {g : X → V} (hg : MemLp g 2 ν) :
    Integrable (fun r => ∫ y, inner ℝ (f r y) (g y) ∂ν) μ ∧
    (∫ y, inner ℝ (avg μ f y) (g y) ∂ν) =
      ∫ r, ∫ y, inner ℝ (f r y) (g y) ∂ν ∂μ := by
  have h := mem_mass hm hf
  have k := hg.comp_snd μ
  have hi : Integrable (fun p : A × X => inner ℝ (f p.1 p.2) (g p.2)) (μ.prod ν) :=
    (h.norm.integrable_mul k.norm).mono'
      (h.aestronglyMeasurable.inner k.aestronglyMeasurable)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [slice_mass' hm hf] with y hy
  have hfy := (mem_mass hm.of_uncurry_right hy).integrable (by norm_num)
  rw [real_inner_comm, avg, ← integral_inner hfy]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

end

end Finn.LiftMild
