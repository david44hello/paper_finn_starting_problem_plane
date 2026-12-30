-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneCases
public import Finn.PlaneKernel
public import Finn.PlaneBase

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneForce

open FarSource Vorticity Adjoint PlaneUnique

/-! Integrating the translated tests against a Gaussian. The pointwise
bounds on translated pairings permit Fubini without global L¹ data. -/

variable {s t r τ : ℝ} {p q : ℝ≥0∞} {f g : Scalar} {w : Flow} {c : Coefficients}

def average (τ : ℝ) (D : Plane) (g : Scalar) : ℝ :=
  ∫ x, heatDensity τ (x-D) * g x

theorem exchange (ht : 0 < τ) (D : Plane) (F : Plane → Plane → ℝ)
    (hm : AEStronglyMeasurable (fun p : Plane × Plane => F p.2 (p.2+p.1)) (volume.prod volume))
    {B : ℝ} (hb : ∀ x, Integrable (fun z => F z (z+x)) ∧
      (∫ z, |F z (z+x)|) ≤ B) :
    (∫ z, ∫ y, heatDensity τ (y-(z+D)) * F z y) =
      average τ D (fun x => ∫ z, F z (z+x)) := by
  let G := fun x z : Plane => heatDensity τ (x-D) * F z (z+x)
  have hg : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) :=
    ((continuous_heatDensity τ).comp (continuous_fst.sub continuous_const)).aestronglyMeasurable.mul hm
  have hi : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity ht]; exact one_ne_zero)
  have hh : Integrable (fun x : Plane => heatDensity τ (x-D)) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right volume (-D)).integrable_comp_of_integrable hi
  have ha : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (integrable_prod_iff hg).mpr ⟨ae_of_all _ fun x => (hb x).1.const_mul (heatDensity τ (x-D)),?_⟩
    refine (hh.norm.mul_const B).mono' hg.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
    simp only [Function.uncurry,G,norm_mul,integral_const_mul]
    rw [norm_norm,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb x).2 (norm_nonneg _)
  unfold average
  simp_rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_integral_swap ha.swap)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← integral_add_left_eq_self _ z]
  simp only [add_sub_add_left_eq_sub]

theorem average_initial (ht : 0 < τ) (D : Plane) (hg : SmoothTest univ g)
    [p.HolderTriple q 1] (hw : MemLp (w s) p volume) :
    (∫ z, ∫ y, curlTerm (heatDensity τ (y - (z+D)) • w s z) g y) =
      average τ D (M w g s) := by
  let G := Geometry.streamVelocity g
  have hG := PlaneBase.test_rotated hg
  have hq : MemLp G q volume := hG.1.continuous.memLp_of_hasCompactSupport hG.2.1
  simp_rw [fun z => (PlaneKernel.curl_gaussian τ (z+D) hg (w s z)).2.2]
  have hM : M w g s = fun x => ∫ z, curlTerm (w s z) g (z+x) := by
    funext x
    change (∫ z, curlTerm (w s z) (moved g x) z) = _
    simp only [curlTerm,dx_moved,moved]
  rw [hM]
  apply exchange ht D (fun z y => curlTerm (w s z) g y) (B :=
    (eLpNorm (w s) p volume * eLpNorm G q volume).toReal)
  · simp only [curlTerm_eq]
    exact hw.aestronglyMeasurable.comp_snd.inner
      (hG.1.continuous.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
  intro x
  let H := fun z => G (z+x)
  have hh : MemLp H q volume := hq.comp_measurePreserving (measurePreserving_add_right volume x)
  have hi := Tested.integrable_inner hw hh
  have he : eLpNorm H q volume = eLpNorm G q volume :=
    eLpNorm_comp_measurePreserving hq.aestronglyMeasurable (measurePreserving_add_right volume x)
  simp only [curlTerm_eq]
  refine ⟨hi,?_⟩
  have hfin := ENNReal.mul_lt_top hw.eLpNorm_lt_top hq.eLpNorm_lt_top
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
  rw [ENNReal.ofReal_toReal hfin.ne, ofReal_integral_eq_lintegral_ofReal hi.abs
    (ae_of_all _ fun _ => abs_nonneg _)]
  have h := eLpNorm_smul_le_mul_eLpNorm (r := 1) (p := p) (q := q)
    hw.norm.aestronglyMeasurable hh.norm.aestronglyMeasurable
  rw [eLpNorm_norm _ hw.aestronglyMeasurable,eLpNorm_norm _ hh.aestronglyMeasurable,he] at h
  refine le_trans (lintegral_mono fun z => ?_) (lintegral_eNorm_le_eLpNorm_one.trans h)
  change ENNReal.ofReal |inner ℝ (w s z) (H z)| ≤ ‖‖w s z‖ * ‖H z‖‖ₑ
  rw [← Real.eNorm_eq_ofReal_abs,eNorm_mul,eNorm_norm,eNorm_norm]
  exact eNorm_inner_le_eNorm _ _

end Finn.PlaneForce
