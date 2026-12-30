-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.InteriorLift

open VolterraSpace Window
variable {K Ω : Set Plane} {T : Evolution} {P : Projection} {a t s : ℝ} {d : Speed}
  {f : Field} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local instance twoFact : Fact (1 ≤ ENNReal.ofReal 2) := exponent_fact one_lt_two

/-- A fixed Stokes smoothing estimate. The target can carry the sum
of the L² norm and a bounded C¹ norm. The constants need not be uniform
in the size of the obstacle or in the length of the time interval. -/
structure Smoothing (K : Set Plane) (T : Evolution) (P : Projection) (a : ℝ)
    (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  embed : Y →L[ℝ] X (exterior K a) 2
  regular : ∀ z, ∃ w : Field, w =ᵐ[dx (exterior K a)] embed z ∧ ContDiffOn ℝ 1 w (exterior K a)
  action : ℝ → X (exterior K a) 2 →L[ℝ] Y
  agrees : ∀ t > 0, ∀ x, embed (action t x) = projected K T P a 2 false 0 t x
  meas : ∀ x, StronglyMeasurable (fun t => action t x)
  bound : ∀ k > 0, ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Ioc 0 k, ∀ x : X (exterior K a) 2,
    MemLp x 4 (dx (exterior K a)) →
    ‖action t x‖ ≤ A * t ^ (-(3/4:ℝ)) * (‖x‖ + (eLpNorm x 4 (dx (exterior K a))).toReal)

private theorem majorant (ht : 0 < t) {p : ℝ} (hp : -1 < p) (hp' : p ≤ 0) :
    IntegrableOn (fun u => (t-u) ^ (-(3/4:ℝ)) * u ^ p) (Ioo 0 t) := by
  have h₁ := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr hp
  have h₂ : IntegrableOn (fun u => (t-u) ^ (-(3/4:ℝ))) (Ioo 0 t) := by
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr
      (by norm_num : (-1:ℝ) < -(3/4:ℝ))
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hi ⊢
    simpa only [sub_zero,sub_self] using (hi.comp_sub_left t).symm
  refine ((h₁.integrable.const_mul ((t/2) ^ (-(3/4:ℝ)))).add
    (h₂.integrable.const_mul ((t/2) ^ p))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hs := hu.1
  have ht' := sub_pos.mpr hu.2
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total u (t/2) with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) h hp') (by positivity)

variable (S : Smoothing K T P a Y) {w : ℝ → X (exterior K a) 2}

theorem smooth_meas (hw : StronglyMeasurable w) (t : ℝ) :
    StronglyMeasurable (fun u => S.action (t-u) (w u)) := by
  induction w, hw using StronglyMeasurable.induction with
  | @ind x s hs =>
    convert ((S.meas x).comp_measurable (measurable_const.sub measurable_id
      : Measurable (fun u : ℝ => t-u))).indicator hs using 1
    funext u
    by_cases h : u ∈ s <;> simp [h]
  | add _ _ _ _ hf hg =>
    simp only [Pi.add_apply,map_add]
    exact hf.add hg
  | lim _ _ hm hl =>
    refine stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.mpr fun u => ?_)
    exact ((S.action (t-u)).continuous.tendsto _).comp (hl u)

/-- The two singular powers in time are both strictly integrable.
This produces a Banach-valued integral of C¹ fields. -/
theorem integrable (ht : 0 < t) (hd : Drift d) (hw : StronglyMeasurable w)
    (h₂ : ∃ M : ℝ, 0 < M ∧ ∀ u ∈ Ioc 0 t, ‖w u‖ ≤ M * u ^ (-(1/2:ℝ)))
    (h₄ : ∃ B : ℝ, 0 < B ∧ ∀ u ∈ Ioc 0 t,
      MemLp (w u) 4 (dx (exterior K a)) ∧
      (eLpNorm (w u) 4 (dx (exterior K a))).toReal ≤ B * u ^ (-(3/4:ℝ))) :
    IntegrableOn (fun u => d u • S.action (t-u) (w u)) (Ioo 0 t) := by
  obtain ⟨M,hM,hm⟩ := h₂
  obtain ⟨B,hB,hb⟩ := h₄
  obtain ⟨A,hA,ha⟩ := S.bound t ht
  have hi := (majorant ht (by norm_num : (-1:ℝ) < -(1/2:ℝ)) (by norm_num)).integrable
  have hj := (majorant ht (by norm_num : (-1:ℝ) < -(3/4:ℝ)) (by norm_num)).integrable
  refine ((hi.const_mul (A*M)).add (hj.const_mul (A*B))).mono'
    (hd.1.stronglyMeasurable.smul (smooth_meas S hw t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu' := Ioo_subset_Ioc_self hu
  have hh := sub_pos.mpr hu.2
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hd.2 u)).trans ?_
  refine (ha _ ⟨hh, sub_le_self _ hu.1.le⟩ _ (hb u hu').1).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (hm u hu') (hb u hu').2)
    (by positivity : 0 ≤ A * (t-u) ^ (-(3/4:ℝ)))).trans_eq (by simp only [Pi.add_apply]; ring)

end Finn.InteriorLift
