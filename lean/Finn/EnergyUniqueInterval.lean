-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyUniqueDifference
public import Finn.EnergyUniqueTesting

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.EnergyUnique

/-! Estimate the difference energy at an arbitrary time. The integrable
coefficient is explicit in the two velocities, with their full L⁴ masses.
No integration by parts in the nonlinear term is needed. -/

variable {Ω : Set Plane} {T : ℝ} {v u : Flow}

def weight (v u : Flow) (p : ℝ × Plane) : ℝ := ‖v p.1 p.2‖ + ‖u p.1 p.2‖

def coefficient (Ω : Set Plane) (v u : Flow) (t : ℝ) : ℝ≥0∞ :=
  ladyConstant ^ 2 * ∫⁻ y, ‖weight v u (t, y)‖ₑ ^ 4 ∂dx Ω

def distanceSq (Ω : Set Plane) (v u : Flow) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm ((v - u) t) 2 (dx Ω) ^ 2

theorem coefficient_measurable (hw : MemLp (weight v u) 4 (cylinder Ω 0 T)) :
    AEMeasurable (coefficient Ω v u) (volume.restrict (Ioo 0 T)) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact aemeasurable_const.mul
    (hw.aestronglyMeasurable.eNorm.pow_const (4 : ℕ)).lintegral_prod_right'

theorem coefficient_finite (hw : MemLp (weight v u) 4 (cylinder Ω 0 T)) :
    (∫⁻ r in Ioo 0 T, coefficient Ω v u r) < ⊤ := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hc := ENNReal.pow_lt_top (n := 2) ladyConstant_lt_top
  have he := norm_four_pow hw.aestronglyMeasurable
  rw [lintegral_prod _ (hw.aestronglyMeasurable.eNorm.pow_const (4 : ℕ))] at he
  unfold coefficient
  rw [lintegral_const_mul' _ _ hc.ne, ← he]
  exact ENNReal.mul_lt_top hc (ENNReal.pow_lt_top hw.eLpNorm_lt_top)

theorem force_pointwise (v u : Flow) (p : ℝ × Plane) :
    magnitude (forcing v u) p ≤ weight v u p * ‖Function.uncurry (v - u) p‖ := by
  have he : forcing v u p.1 p.2 =
      -(tensor (v p.1) (v p.1) p.2 - tensor (u p.1) (u p.1) p.2) := by
    simp only [forcing, negativeProduct, Pi.sub_apply, Pi.neg_apply]
    abel
  rw [magnitude, he]
  simpa only [matrixSize, Pi.neg_apply, norm_neg, weight, Function.uncurry, Pi.sub_apply]
    using Rigidity.tensor_difference_le (v p.1) (u p.1) p.2

private theorem norm_le_dirichlet {G : Force} (hG : MemLp G 2 (dx Ω)) :
    eLpNorm G 2 (dx Ω) ^ 2 ≤ Poincare.dirichlet Ω G := by
  rw [norm_two_sq hG.aestronglyMeasurable]
  refine lintegral_mono fun y => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (Extension.norm_le_matrixSize _) _)

private theorem young (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rw [sq, sq]
  rcases le_total x y with h | h
  · exact (mul_le_mul_left h _).trans le_add_self
  · exact (mul_le_mul_right h _).trans le_self_add

/-- Hölder, Ladyzhenskaya and Young at one time slice. The dissipation
on the right will cancel the term retained in `endpoint`. -/
theorem force_slice (hΩ : MeasurableSet Ω) {t : ℝ} {G : Force}
    (hz : ZeroTrace Ω ((v - u) t) G)
    (hb : AEStronglyMeasurable (fun y => weight v u (t, y)) (dx Ω))
    (hf : AEStronglyMeasurable (fun y => magnitude (forcing v u) (t, y)) (dx Ω)) :
    Poincare.dirichlet Ω (forcing v u t) ≤
      coefficient Ω v u t * distanceSq Ω v u t + Poincare.dirichlet Ω G := by
  let b := fun y => weight v u (t, y)
  let f := fun y => magnitude (forcing v u) (t, y)
  let z := (v - u) t
  have he : Poincare.dirichlet Ω (forcing v u t) = eLpNorm f 2 (dx Ω) ^ 2 := by
    rw [norm_two_sq hf]
    refine lintegral_congr fun y => ?_
    have hn : 0 ≤ matrixSize (forcing v u t y) := Real.sqrt_nonneg _
    rw [magnitude, ← ofReal_norm, Real.norm_of_nonneg hn, ENNReal.ofReal_pow hn]
  have hholder : eLpNorm f 2 (dx Ω) ≤ eLpNorm b 4 (dx Ω) * eLpNorm z 4 (dx Ω) := by
    have := four_four
    refine le_trans ?_ (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := b) (f := z) (r := 2)
      (by norm_num))
    refine eLpNorm_mono hf fun y => ?_
    change ‖f y‖ ≤ ‖b y • z y‖
    rw [Real.norm_of_nonneg (show 0 ≤ f y from Real.sqrt_nonneg _), norm_smul,
      Real.norm_of_nonneg (show 0 ≤ b y by unfold b weight; positivity)]
    exact force_pointwise v u (t, y)
  rw [he, coefficient, ← norm_four_pow hb]
  calc
    _ ≤ (eLpNorm b 4 (dx Ω) * eLpNorm z 4 (dx Ω)) ^ 2 := pow_le_pow_left₀ bot_le hholder _
    _ ≤ eLpNorm b 4 (dx Ω) ^ 2 *
        (ladyConstant * (eLpNorm z 2 (dx Ω) * eLpNorm G 2 (dx Ω))) := by
      rw [mul_pow]
      exact mul_le_mul_right (lady hΩ hz) _
    _ = (ladyConstant * eLpNorm b 4 (dx Ω) ^ 2 * eLpNorm z 2 (dx Ω)) *
        eLpNorm G 2 (dx Ω) := by ring
    _ ≤ _ := by
      refine (young _ _).trans (add_le_add ?_ (norm_le_dirichlet hz.2.1))
      rw [mul_pow, mul_pow, ← pow_mul]
      exact le_rfl

/-- Integrate the pointwise bound in time, then cancel the finite
Dirichlet mass. The left side is the actual squared spatial L² distance. -/
theorem difference_inequality (hΩ : MeasurableSet Ω) {G : Stress}
    (hw : MemLp (weight v u) 4 (cylinder Ω 0 T))
    (hf : MemLp (Function.uncurry (forcing v u)) 2 (cylinder Ω 0 T))
    (hG : MemLp (Function.uncurry G) 2 (cylinder Ω 0 T))
    (htr : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω ((v - u) t) (G t))
    (hen : distanceSq Ω v u T + stressMass Ω G T ≤ stressMass Ω (forcing v u) T) :
    distanceSq Ω v u T ≤ ∫⁻ t in Ioo 0 T, coefficient Ω v u t * distanceSq Ω v u t := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hm : AEMeasurable (fun t => Poincare.dirichlet Ω (G t))
      (volume.restrict (Ioo 0 T)) :=
    (Disc.integrable_matrixSize_sq hG).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      |>.lintegral_prod_right'
  refine ENNReal.le_of_add_le_add_right (stressMass_lt_top hG).ne (hen.trans ?_)
  unfold stressMass
  rw [← lintegral_add_right' _ hm]
  refine lintegral_mono_ae ?_
  filter_upwards [htr, hw.aestronglyMeasurable.prodMk_left,
    (magnitude_measurable hf).prodMk_left] with t ht hb h
  exact force_slice hΩ ht hb h

end Finn.EnergyUnique
