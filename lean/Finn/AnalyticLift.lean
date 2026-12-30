-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnalyticTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialEmbedding


attribute [local instance] fact8
variable {Ω : Set Plane}

namespace Analytic

variable {T : Evolution} {a t : ℝ} (A : Analytic Ω T a)

def coordinate (t : ℝ) (f : L Ω) (s : I) : L Ω :=
  (s:ℝ)^(-(3/8):ℝ) • (A.heat.S s (A.heat.S t f) - A.heat.S t f)

theorem coordinate_cont (ht : t ∈ Ioc (0:ℝ) 1) (f : L Ω) :
    Continuous (A.coordinate t f) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases s.property.1.eq_or_lt with e|h
  · have h0 : A.coordinate t f s = 0 := by
      unfold coordinate
      rw [← e,Real.zero_rpow (by norm_num : (-(3/8):ℝ) ≠ 0),zero_smul]
    have hlim : Tendsto (fun r : I => (r:ℝ)^(5/8:ℝ) * (A.M / t * ‖f‖)) (𝓝 s) (𝓝 0) := by
      have hc : Continuous (fun r : I => (r:ℝ)^(5/8:ℝ) * (A.M / t * ‖f‖)) :=
        (continuous_subtypeVal.rpow_const (fun _ => Or.inr (by norm_num))).mul continuous_const
      simpa only [← e, Real.zero_rpow (by norm_num : (5/8:ℝ) ≠ 0), zero_mul] using hc.tendsto s
    rw [ContinuousAt,h0]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hlim)
    intro r
    unfold coordinate
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg r.property.1 _)]
    rcases r.property.1.eq_or_lt with hr|hr
    · rw [← hr,Real.zero_rpow (by norm_num : (-(3/8):ℝ) ≠ 0), zero_mul,
        Real.zero_rpow (by norm_num : (5/8:ℝ) ≠ 0),zero_mul]
    refine (mul_le_mul_of_nonneg_left (A.time_bound ht ⟨hr,r.property.2⟩ f)
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [show (5/8:ℝ) = -(3/8)+1 by norm_num, Real.rpow_add hr,Real.rpow_one]
    ring
  have hc : ContinuousAt (fun r : I => (r:ℝ) ^ (-(3/8):ℝ)) s :=
    continuous_subtypeVal.continuousAt.rpow_const (Or.inl h.ne')
  have hd : ContinuousAt (fun r => A.heat.S r (A.heat.S t f)) (s:ℝ) :=
    (A.deriv s ⟨h,s.property.2.trans (by norm_num)⟩ _).1.continuousAt
  exact hc.smul ((hd.comp continuous_subtypeVal.continuousAt).sub continuousAt_const)

def lift (t : ℝ) (f : L Ω) : graph A.heat (3/8) := by
  by_cases ht : t ∈ Ioc (0:ℝ) 1
  · exact ⟨(A.heat.S t f,⟨A.coordinate t f, A.coordinate_cont ht f⟩), fun _ => rfl⟩
  · exact 0

theorem lift_val (ht : t ∈ Ioc (0:ℝ) 1) (f : L Ω) :
    base A.heat (3/8) (A.lift t f) = A.heat.S t f := by
  rw [lift,dite_eq_left ht]; rfl

theorem lift_bound (ht : t ∈ Ioc (0:ℝ) 1) (f : L Ω) :
    ‖A.lift t f‖ ≤ (A.M + 1)^2 * t^(-(3/8):ℝ) * ‖f‖ := by
  refine graph_bound _ (by norm_num) ?_ ?_
  · rw [A.lift_val ht]
    have h := A.pos
    exact (A.bound t ht f).trans (mul_le_mul_of_nonneg_right
      ((show A.M ≤ (A.M + 1)^2 by nlinarith [sq_nonneg A.M]).trans
        (le_mul_of_one_le_right (sq_nonneg _)
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)))) (norm_nonneg _))
  intro s hs
  rw [A.lift_val ht]
  exact A.smooth_bound ht hs f

end Analytic
end Finn.SpatialEmbedding
