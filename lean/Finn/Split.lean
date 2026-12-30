-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DiscBounds
public import Finn.HardyLp
public import Finn.Far

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Split

open KernelSpace DiscBounds

def budget (K : Set Plane) (P : EnergyData) : ℝ≥0∞ :=
  inputMass (exterior K P.a) P.z₀ P.f P.T

def size (K : Set Plane) (P : EnergyData) : ℝ≥0∞ :=
  localMass (exterior K P.a) P.z P.T ^ (1/2:ℝ) + budget K P ^ (1/2:ℝ)

/-- The cutoff and extension step in Lemma 9, before integration of the
spatial kernels. The localized contribution includes the mean-zero
correction and the two annular source terms. The whole-space term has
source G on all of spacetime, including the backward heat extension. -/
def Representation (K : Set Plane) (L : HeatKernel) (D : ℝ) : Prop :=
  ∀ P : EnergyData, P.Valid K → ∃ (G : Stress) (v : Flow),
    MemLp (Function.uncurry G) 2 volume ∧
    eLpNorm (Function.uncurry G) 2 volume ^ 2 ≤ ENNReal.ofReal D * budget K P ∧
    Measurable (Function.uncurry v) ∧
    (∀ᵐ y ∂dx far, (fun t => P.z t y) =ᵐ[volume.restrict (Ioo 0 P.T)]
      fun t => v t y + potential P.h L G t y) ∧
    ∀ᵐ y ∂dx far, timeNorm v P.T y ≤ Far.majorant D (size K P) 0 y

private theorem measurable_timeNorm (v : Flow) (hv : Measurable (Function.uncurry v)) (T : ℝ) :
    Measurable (timeNorm v T) := by
  have h (y : Plane) :
      timeNorm v T y = (∫⁻ t in Ioo 0 T, ‖v t y‖ₑ ^ 2) ^ (1/2:ℝ) := by
    have hm : Measurable (fun t => v t y) := hv.of_uncurry_right
    have e := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume.restrict (Ioo 0 T))
      (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num) hm.aestronglyMeasurable
    simpa [timeNorm] using e
  rw [funext h]
  exact ((hv.eNorm.pow_const (2:ℕ)).lintegral_prod_left (μ := volume.restrict (Ioo 0 T))).pow_const _

private theorem measurable_V {L : HeatKernel} {C : ℝ} {G : Stress} {h : Speed}
    (hh : Start h) (hL : ProjectedKernelBound L C) (hG : MemLp (Function.uncurry G) 2 volume) :
    Measurable (Function.uncurry (potential h L G)) := by
  let g := Function.curry (hG.aemeasurable.mk (Function.uncurry G))
  have heq : Function.uncurry G =ᵐ[volume] Function.uncurry g := hG.aemeasurable.ae_eq_mk
  rw [HardyLp.potential_congr_ae heq]
  exact measurable_potential hh hL.1 hG.aemeasurable.measurable_mk

theorem weighted_timeNorm (V : Flow) (hm : Measurable (Function.uncurry V)) (T : ℝ) :
    (∫⁻ y in far, (timeNorm V T y / ENNReal.ofReal (wake y)) ^ 2) ≤
      eLpNorm (Function.uncurry fun t y => (wake y)⁻¹ • V t y) 2 volume ^ 2 := by
  let W := Function.uncurry fun (t : ℝ) (y : Plane) => (wake y)⁻¹ • V t y
  have hw : Measurable W := by
    have : Measurable fun p : ℝ × Plane => (wake p.2)⁻¹ := by unfold wake; fun_prop
    exact this.smul hm
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) two_ne_zero
    hw.aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at he
  change _ ≤ eLpNorm W 2 volume ^ 2
  rw [he]
  conv_rhs => rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hw.eNorm.pow_const (2:ℕ)).aemeasurable]
  have hfar : MeasurableSet far := by
    unfold far radius
    exact measurableSet_le measurable_const (by fun_prop)
  refine le_trans ?_ (setLIntegral_le_lintegral far _)
  refine setLIntegral_mono' hfar ?_
  intro y hy
  have hpos : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hy)
  have hf : Measurable (fun t => V t y) := hm.of_uncurry_right
  have hs := eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict (Ioo 0 T)) (p := 2)
    two_ne_zero hf.aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hs
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hpos, mul_comm, mul_pow, timeNorm, hs,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine le_trans (setLIntegral_le_lintegral _ _) (lintegral_mono fun t => ?_)
  change _ ≤ ‖(wake y)⁻¹ • V t y‖ₑ ^ 2
  have heq : ‖(wake y)⁻¹‖ₑ = ENNReal.ofReal ((wake y)⁻¹) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  rw [eNorm_smul, heq, mul_pow]


/-- The heat-kernel estimate and the localized-source decomposition imply
the two time-norm bounds used in the comparison with the distant disc. -/
theorem decomposition {K : Set Plane} {L : HeatKernel} {C D : ℝ} (hC : 0 ≤ C)
    (hL : ProjectedKernelBound L C) (hD : 0 ≤ D) (hs : Representation K L D) :
    ∃ B : ℝ, 0 ≤ B ∧ DiscBounds.Decomposition K B := by
  obtain ⟨A,hA,hest⟩ := lemma8_eLpNorm C hC
  let B := max (207625 * D) (A^2 * D)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro P hP
  obtain ⟨G,v,hG,hG₂,hv,hz,hnear⟩ := hs P hP
  have hh : Start P.h := hP.2.1
  have hV := measurable_V hh hL hG
  let V := potential P.h L G
  refine ⟨timeNorm v P.T, timeNorm V P.T, (measurable_timeNorm _ hv _).aemeasurable,
    (measurable_timeNorm _ hV _).aemeasurable, ?_, ?_, ?_⟩
  · filter_upwards [hz] with y hy
    rw [eLpNorm_congr_ae hy]
    exact eLpNorm_add_le (f := fun t => v t y) (g := fun t => V t y) (by norm_num)
  · have hfar : MeasurableSet far := by
      unfold far radius
      exact measurableSet_le measurable_const (by fun_prop)
    filter_upwards [hnear, ae_restrict_mem (μ := volume) hfar] with y hy hyf
    have hpos : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hyf)
    refine hy.trans ?_
    rw [ENNReal.le_div_iff_mul_le (by exact Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
      (by exact Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (Far.weighted_majorant_le D bot_le hyf).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · have hW := (hest _ hh L hL G hG).2.2
    refine (weighted_timeNorm V hV P.T).trans ((pow_le_pow_left hW 2).trans ?_)
    rw [mul_pow, ← ENNReal.ofReal_pow hA.le]
    refine (mul_le_mul_right hG₂ _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end Finn.Split
