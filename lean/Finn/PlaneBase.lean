-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.WholeLinear
public import Finn.WholeEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneBase

open Vorticity Adjoint
open scoped ContDiff

variable {g : Scalar} {f G : Field} {τ : ℝ} {p q : ℝ≥0∞}

def gradient (g : Scalar) : Field := fun y => !₂[Dx 0 g y, Dx 1 g y]

theorem test_gradient (hg : SmoothTest univ g) : SmoothTest univ (gradient g) := by
  refine ⟨?_, hg.2.1.of_isClosed_subset (isClosed_tsupport _) ?_, subset_univ _⟩
  · apply contDiff_euclidean.mpr
    intro i
    fin_cases i <;> simp only [gradient, Fin.zero_eta, Fin.reduceFinMk] <;>
      exact smooth_Dx hg.1 _
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra h
  apply hy
  ext i
  fin_cases i <;> simp [gradient, Dx, fderiv_of_notMem_tsupport ℝ h]

theorem test_rotated (hg : SmoothTest univ g) : SmoothTest univ (Geometry.streamVelocity g) := by
  refine ⟨Geometry.smooth_streamVelocity hg.1,
    hg.2.1.of_isClosed_subset (isClosed_tsupport _) ?_, subset_univ _⟩
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra h
  apply hy
  ext i
  fin_cases i <;> simp [Geometry.streamVelocity, Dx, fderiv_of_notMem_tsupport ℝ h]

theorem dot_gradient (v : Vec) (g : Scalar) (y : Plane) :
    inner ℝ v (gradient g y) = ∑ i, v i * Dx i g y := by
  simp [gradient, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

theorem translated (hf : Solenoidal univ f) (hg : SmoothTest univ g) (z : Plane) :
    (∫ x, inner ℝ (f (x + z)) (gradient g x)) = 0 := by
  let φ := fun x : Plane => g (x + -z)
  have hs : SmoothTest univ φ :=
    ⟨hg.1.comp (contDiff_id.add contDiff_const), hg.2.1.comp_homeomorph (Homeomorph.addRight (-z)),
      subset_univ _⟩
  have h := hf φ hs
  rw [dx,Measure.restrict_univ,← integral_add_right_eq_self _ z] at h
  simpa only [φ, Dx, fderiv_comp_add_right, add_neg_cancel_right, dot_gradient] using h

/-- A translated field and a fixed test have a uniform Hölder bound.
Consequently the Gaussian average can be moved outside the pairing. -/
theorem shift_integrable [p.HolderTriple q 1] (hf : MemLp f p volume)
    (hG : MemLp G q volume) (ht : 0 < τ) (D : Plane) :
    Integrable (fun x : Plane × Plane =>
      heatDensity τ (-D-x.2) * inner ℝ (f (x.1+x.2)) (G x.1)) (volume.prod volume) := by
  have h₁ : AEStronglyMeasurable (fun x : Plane × Plane => f (x.1+x.2)) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_add _ _)
  have h₂ : Continuous (fun x : Plane × Plane => heatDensity τ (-D-x.2)) :=
    (continuous_heatDensity τ).comp (continuous_const.sub continuous_snd)
  have hm : AEStronglyMeasurable (fun x : Plane × Plane =>
      heatDensity τ (-D-x.2) * inner ℝ (f (x.1+x.2)) (G x.1)) (volume.prod volume) :=
    h₂.aestronglyMeasurable.mul (h₁.inner hG.aestronglyMeasurable.comp_fst)
  have hb (z : Plane) :
      (∫⁻ x, ‖heatDensity τ (-D-z) * inner ℝ (f (x+z)) (G x)‖ₑ) ≤
        ‖heatDensity τ (-D-z)‖ₑ * (eLpNorm f p volume * eLpNorm G q volume) := by
    simp_rw [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    apply mul_le_mul_right
    have h := hf.comp_measurePreserving (measurePreserving_add_right volume z)
    have hi := eLpNorm_smul_le_mul_eLpNorm (r := 1) (p := p) (q := q)
      h.norm.aestronglyMeasurable hG.norm.aestronglyMeasurable
    rw [eLpNorm_norm _ h.aestronglyMeasurable, eLpNorm_norm _ hG.aestronglyMeasurable,
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_add_right volume z)] at hi
    refine le_trans (lintegral_mono fun x => ?_) (lintegral_eNorm_le_eLpNorm_one.trans hi)
    change ‖inner ℝ (f (x+z)) (G x)‖ₑ ≤ ‖‖f (x+z)‖ * ‖G x‖‖ₑ
    rw [eNorm_mul,eNorm_norm,eNorm_norm]
    exact eNorm_inner_le_eNorm _ _
  have hH : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity ht]; exact one_ne_zero)
  have hD := (Measure.measurePreserving_sub_left volume (-D)).integrable_comp_of_integrable hH
  refine ⟨hm, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [lintegral_prod_symm _ hm.eNorm]
  refine (lintegral_mono hb).trans_lt ?_
  rw [lintegral_mul_const' _ _ (ENNReal.mul_lt_top hf.eLpNorm_lt_top hG.eLpNorm_lt_top).ne]
  exact ENNReal.mul_lt_top (hasFiniteIntegral_iff_eNorm.mp hD.hasFiniteIntegral)
    (ENNReal.mul_lt_top hf.eLpNorm_lt_top hG.eLpNorm_lt_top)

theorem solenoidal [p.HolderTriple q 1] (hf : MemLp f p volume)
    (hd : Solenoidal univ f) (ht : 0 < τ)
    (hi : ∀ x : Plane, Integrable (fun z => heatDensity τ (x-z) • f z))
    (D : Plane) : Solenoidal univ (fun x => Extension.heat f τ (x-D)) := by
  intro g hg
  have hG := test_gradient hg
  have hm : MemLp (gradient g) q volume :=
    hG.1.continuous.memLp_of_hasCompactSupport hG.2.1
  have he (x : Plane) :
      inner ℝ (Extension.heat f τ (x-D)) (gradient g x) =
        ∫ z, heatDensity τ (-D-z) * inner ℝ (f (x+z)) (gradient g x) := by
    rw [Extension.heat,real_inner_comm,← integral_inner (hi (x-D)),
      ← integral_add_left_eq_self _ x]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [real_inner_comm,real_inner_smul_left,show x-D-(x+z) = -D-z by abel]
  rw [dx,Measure.restrict_univ]
  simp_rw [← dot_gradient,he]
  rw [integral_integral_swap (shift_integrable hf hm ht D)]
  simp only [integral_const_mul, translated hd hg, mul_zero, integral_zero]

end Finn.PlaneBase
