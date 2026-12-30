-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ExtensionHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

open Adjoint

/-! ## The semigroup law on L² initial fields -/

variable {a b : ℝ} {u : Field}

private theorem complete_square (ha : 0 < a) (hb : 0 < b) (x y z : ℝ) :
    (x-y)^2 / (4*a) + (y-z)^2 / (4*b) =
    (x-z)^2 / (4*(a+b)) + ((b*x+a*z)/(a+b)-y)^2 / (4*(a*b/(a+b))) := by
  field_simp
  ring

/-- Completing the square leaves a translated probability density, with
lag the reciprocal of the sum of the reciprocal lags. -/
theorem density_product (ha : 0 < a) (hb : 0 < b) (x y z : Plane) :
    heatDensity a (x-y) * heatDensity b (y-z) = heatDensity (a+b) (x-z) *
      heatDensity (a*b/(a+b))
        (((b*x.1+a*z.1)/(a+b), (b*x.2+a*z.2)/(a+b)) - y) := by
  unfold heatDensity
  rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
  congr 1
  · apply congrArg Real.exp
    have hr (p : Plane) : radius p ^ 2 = p.1^2 + p.2^2 := Real.sq_sqrt (by positivity)
    have hx := complete_square ha hb x.1 y.1 z.1
    have hy := complete_square ha hb x.2 y.2 z.2
    simp only [add_div] at hx hy
    simp only [hr, Prod.fst_sub, Prod.snd_sub, neg_div, add_div]
    linarith only [hx, hy]
  · field_simp

theorem integral_density_product (ha : 0 < a) (hb : 0 < b) (x z : Plane) :
    Integrable (fun y => heatDensity a (x-y) * heatDensity b (y-z)) ∧
    (∫ y, heatDensity a (x-y) * heatDensity b (y-z)) = heatDensity (a+b) (x-z) := by
  have hp : 0 < a*b/(a+b) := by positivity
  have hi : Integrable (heatDensity (a*b/(a+b))) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity hp]; exact one_ne_zero)
  simp_rw [density_product ha hb]
  exact ⟨(hi.comp_sub_left _).const_mul _, by
    rw [integral_const_mul, integral_sub_left_eq_self _ volume _, integral_heatDensity hp, mul_one]⟩

/-- Absolute integrability needed to apply Fubini in the heat semigroup
law. No compact support or boundedness of u is required. -/
theorem integrable_density_product (hu : MemLp u 2 volume) (ha : 0 < a) (hb : 0 < b)
    (x : Plane) : Integrable (Function.uncurry (fun y z =>
      (heatDensity a (x-y) * heatDensity b (y-z)) • u z)) (volume.prod volume) := by
  have hc : Continuous (fun p : Plane × Plane => heatDensity a (x-p.1) * heatDensity b (p.1-p.2)) :=
    ((continuous_heatDensity a).comp (continuous_const.sub continuous_fst)).mul
      ((continuous_heatDensity b).comp (continuous_fst.sub continuous_snd))
  refine (integrable_prod_iff' (hc.aestronglyMeasurable.smul hu.aestronglyMeasurable.comp_snd)).mpr
    ⟨Eventually.of_forall fun z => (integral_density_product ha hb x z).1.smul_const (u z), ?_⟩
  refine (integrable_heat hu (add_pos ha hb) x).norm.congr (Eventually.of_forall fun z => ?_)
  change ‖heatDensity (a+b) (x-z) • u z‖ =
    ∫ y, ‖(heatDensity a (x-y) * heatDensity b (y-z)) • u z‖
  simp only [norm_smul, Real.norm_of_nonneg (heatDensity_nonneg (add_pos ha hb) _),
    Real.norm_of_nonneg (mul_nonneg (heatDensity_nonneg ha _) (heatDensity_nonneg hb _))]
  rw [integral_mul_const, (integral_density_product ha hb x z).2]

theorem heat_semigroup (hu : MemLp u 2 volume) (ha : 0 < a) (hb : 0 < b) (x : Plane) :
    heat (heat u b) a x = heat u (a+b) x := by
  calc
    _ = ∫ y, ∫ z, (heatDensity a (x-y) * heatDensity b (y-z)) • u z := by
      simp only [heat, mul_smul, integral_smul]
    _ = ∫ z, ∫ y, (heatDensity a (x-y) * heatDensity b (y-z)) • u z :=
      integral_integral_swap (integrable_density_product hu ha hb x)
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [integral_smul_const, (integral_density_product ha hb x z).2]

end Finn.Extension
