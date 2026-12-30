-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnalyticStep
public import Finn.AnalyticInclusion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialEmbedding


attribute [local instance] fact8
variable {Ω : Set Plane}

namespace Analytic

variable {T : Evolution} {a t : ℝ} (A : Analytic Ω T a)

open Classical in
def pack (Ω : Set Plane) (f : Field) : L Ω :=
  if h : MemLp f 8 (dx Ω) then h.toLp f else 0

theorem step (ht : t ∈ Ioc (0:ℝ) 1) (w : X A.heat) :
    ‖includeLower A.heat (A.lift t (base A.heat (3/8) w)) - includeLower A.heat w‖ ≤
      (A.M + 1)^2 * t^(1/8:ℝ) * ‖w‖ := by
  refine graph_bound _ (by norm_num) ?_ ?_
  · rw [map_sub,base_lower,base_lower,A.lift_val ht]
    have hM := A.pos
    refine (diff_le w ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num : (1/8:ℝ) ≤ 3/8)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg ht.1.le _) (by nlinarith))
  intro s hs
  rw [map_sub (base _ _),base_lower,base_lower,A.lift_val ht]
  exact A.mixed ht hs w

/-- Continuous increments in the same L⁸ space model both intermediate
domains. No fractional-domain estimate or embedding is needed as data. -/
def domains : Domains Ω T a (X A.heat) (Y A.heat) where
  weak := toInput A.heat
  j := includeLower A.heat
  inj := include_inj A.heat
  S t f := A.lift t (pack Ω f)
  C := (A.M+1)^2
  nonneg := sq_nonneg _
  forward := by
    intro s t ht f hf hs
    change T.forward a 0 t s f =ᵐ[dx Ω]
      base A.heat (1/4) (includeLower A.heat (A.lift (t-s) (pack Ω f)))
    rw [base_lower,A.lift_val ht,pack,dite_eq_left hf]
    exact A.forward _ _ ht f hf hs
  smoothing := by
    intro t ht f hf _
    rw [pack,dite_eq_left hf,← Lp.norm_toLp f hf]
    rw [show (-3/8:ℝ) = -(3/8) by norm_num]
    exact A.lift_bound ht _
  increment := by
    intro t ht w f hf
    change f =ᵐ[dx Ω] base A.heat (1/4) (includeLower A.heat w) at hf
    rw [base_lower] at hf
    have hm := (Lp.memLp (base A.heat (3/8) w)).ae_eq hf.symm
    have e : pack Ω f = base A.heat (3/8) w := by
      rw [pack,dite_eq_left hm]
      exact Lp.ext (hm.coeFn_toLp.trans hf)
    rw [e]
    exact A.step ht w

include A in
theorem estimates : Estimates Ω T a := by
  let : Fact ((8:ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  have : SecondCountableTopology (L Ω) := by unfold L dx; infer_instance
  have : SecondCountableTopology C(I,L Ω) := by infer_instance
  have : SecondCountableTopology (L Ω × C(I,L Ω)) := by infer_instance
  exact ⟨X A.heat,Y A.heat, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨A.domains⟩⟩

end Analytic
end Finn.SpatialEmbedding
