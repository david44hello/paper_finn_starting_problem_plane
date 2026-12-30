-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnalyticGraph

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialEmbedding


attribute [local instance] fact8
variable {Ω : Set Plane}

/-- Zero-speed operator estimates in the single space L⁸. All times
are strictly positive. The family acts on arbitrary data by projection. -/
structure Analytic (Ω : Set Plane) (T : Evolution) (a : ℝ) where
  heat : Heat Ω
  forward : ∀ s t, t-s ∈ Ioc 0 1 → ∀ f : Field, ∀ hf : MemLp f 8 (dx Ω), Solenoidal Ω f →
    T.forward a 0 t s f =ᵐ[dx Ω] heat.S (t-s) (hf.toLp f)
  add : ∀ s ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1, ∀ f, heat.S s (heat.S t f) = heat.S (t+s) f
  M : ℝ
  pos : 0 < M
  bound : ∀ t ∈ Ioc (0:ℝ) 1, ∀ f, ‖heat.S t f‖ ≤ M * ‖f‖
  deriv : ∀ t ∈ Ioc (0:ℝ) 2, ∀ f, DifferentiableAt ℝ (fun r => heat.S r f) t ∧
    ‖_root_.deriv (fun r => heat.S r f) t‖ ≤ M / t * ‖f‖

variable {T : Evolution} {a t s : ℝ} (A : Analytic Ω T a)

namespace Analytic

theorem time_bound (ht : t ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1) (f : L Ω) :
    ‖A.heat.S s (A.heat.S t f) - A.heat.S t f‖ ≤ A.M / t * ‖f‖ * s := by
  have st : t ≤ t+s := le_add_of_nonneg_right hs.1.le
  have sub : Icc t (t+s) ⊆ Ioc (0:ℝ) 2 := by
    intro r hr
    exact ⟨ht.1.trans_le hr.1, hr.2.trans (by linarith [ht.2,hs.2])⟩
  rw [A.add s hs t ht]
  have h := (convex_Icc t (t+s)).norm_image_sub_le_of_norm_deriv_le
    (f := fun r => A.heat.S r f) (C := A.M / t * ‖f‖)
    (fun r hr => (A.deriv _ (sub hr) f).1)
    (fun r hr => (A.deriv _ (sub hr) f).2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left A.pos.le ht.1 hr.1) (norm_nonneg _)))
    (left_mem_Icc.mpr st) (right_mem_Icc.mpr st)
  simpa only [add_sub_cancel_left,Real.norm_of_nonneg hs.1.le] using h

theorem smooth_bound (ht : t ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1) (f : L Ω) :
    ‖A.heat.S s (A.heat.S t f) - A.heat.S t f‖ ≤
      s^(3/8:ℝ) * ((A.M + 1)^2 * t^(-(3/8):ℝ) * ‖f‖) := by
  have hM := A.pos
  have ht₀ := ht.1
  have hs₀ := hs.1
  have eq : s ^ (3/8:ℝ) * ((A.M + 1)^2 * t^(-(3/8):ℝ) * ‖f‖) =
      (s/t) ^ (3/8:ℝ) * ((A.M + 1)^2 * ‖f‖) := by
    rw [Real.div_rpow hs₀.le ht₀.le,Real.rpow_neg ht₀.le,div_eq_mul_inv]; ring
  rw [eq]
  rcases le_total s t with h|h
  · refine (A.time_bound ht hs f).trans ?_
    rw [show A.M / t * ‖f‖ * s = s / t * (A.M * ‖f‖) by ring]
    exact mul_le_mul (Real.self_le_rpow_of_le_one (by positivity)
      ((div_le_one ht₀).mpr h) (by norm_num))
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A.M]) (norm_nonneg _))
      (by positivity) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add (A.bound s hs _) le_rfl).trans ?_)
  rw [← add_one_mul]
  refine (mul_le_mul_of_nonneg_left (A.bound t ht f) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by nlinarith : (A.M + 1)*A.M ≤ (A.M+1)^2)
    (norm_nonneg _)).trans (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow ((one_le_div ht₀).mpr h) (by norm_num)))

end Analytic
end Finn.SpatialEmbedding
