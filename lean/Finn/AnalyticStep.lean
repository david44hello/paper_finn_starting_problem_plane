-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnalyticLift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialEmbedding


attribute [local instance] fact8
variable {Ω : Set Plane}

namespace Analytic
variable {T : Evolution} {a t s : ℝ} (A : Analytic Ω T a)

/-- Estimate a mixed increment, putting the small factor on the shorter
delay. Since the operators commute, either difference goes first. -/
theorem mixed (ht : t ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1)
    (w : graph A.heat (3/8)) :
    let f := base A.heat (3/8) w
    ‖A.heat.S s (A.heat.S t f - f) - (A.heat.S t f - f)‖ ≤
      s^(1/4:ℝ) * ((A.M+1)^2 * t^(1/8:ℝ) * ‖w‖) := by
  intro f
  have hM := A.pos
  have hs₀ := hs.1
  have ht₀ := ht.1
  have b (u v : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1) :
      ‖A.heat.S u (A.heat.S v f - f) - (A.heat.S v f - f)‖ ≤
        (A.M+1)^2 * v^(3/8:ℝ) * ‖w‖ := by
    refine (norm_sub_le _ _).trans ((add_le_add (A.bound u hu _) le_rfl).trans ?_)
    rw [← add_one_mul,mul_assoc]
    exact mul_le_mul (by nlinarith [sq_nonneg A.M]) (diff_le w hv) (norm_nonneg _) (sq_nonneg _)
  have e : s^(1/4:ℝ) * ((A.M+1)^2 * t^(1/8:ℝ) * ‖w‖) =
      (A.M+1)^2 * (s^(1/4:ℝ) * t^(1/8:ℝ)) * ‖w‖ := by ring
  rw [e]
  rcases le_total t s with h|h
  · refine (b s t hs ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (norm_nonneg _))
    rw [show (3/8:ℝ) = 1/4 + 1/8 by norm_num,Real.rpow_add ht₀]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht₀.le h (by norm_num)) (by positivity)
  have comm : A.heat.S s (A.heat.S t f - f) - (A.heat.S t f - f) =
      A.heat.S t (A.heat.S s f - f) - (A.heat.S s f - f) := by
    rw [map_sub,map_sub,A.add s hs t ht,A.add t ht s hs, add_comm s t]
    abel
  rw [comm]
  refine (b t s ht hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (norm_nonneg _))
  rw [show (3/8:ℝ) = 1/4 + 1/8 by norm_num,Real.rpow_add hs₀]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs₀.le h (by norm_num)) (by positivity)

end Analytic
end Finn.SpatialEmbedding
