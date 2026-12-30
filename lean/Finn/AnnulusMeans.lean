-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusTranslate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Annulus

open Metric

/-! Finite measurements of a field on small balls. No partition with a
bounded overlap constant is required. For each point use just one ball
containing it, then dominate its oscillation by the centered double ball. -/

variable {f : Field} {x y : Plane} {S Y : Set Plane} {r : ℝ} {A B : ℝ≥0∞}

theorem ball_integrable (hf : MemLp f 4 volume) (y : Plane) (r : ℝ) :
    IntegrableOn f (ball y r) := by
  have : IsFiniteMeasure (volume.restrict (ball y r)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  exact (hf.restrict _).integrable (by norm_num)

theorem point_mean (hf : MemLp f 4 volume) (hx : x ∈ ball y r) :
    volume (ball (0 : Plane) r) * ‖f x‖ₑ ≤
      ‖∫ w in ball y r, f w‖ₑ + ∫⁻ z in ball (0 : Plane) (2*r), ‖diff f z x‖ₑ := by
  let D := ball y r
  have hD : volume D < ⊤ := measure_ball_lt_top
  have he : volume (ball (0 : Plane) r) * ‖f x‖ₑ =
      ‖(∫ w in D, f w) - ∫ w in D, f w - f x‖ₑ := by
    rw [integral_sub (ball_integrable hf y r) (integrableOn_const hD.ne),
      sub_sub_cancel, setIntegral_const, eNorm_smul,
      Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal hD.ne,
      Measure.addHaar_ball_center volume y]
  rw [he]
  refine eNorm_sub_le.trans (add_le_add le_rfl
    ((eNorm_integral_le_lintegral_eNorm _).trans ?_))
  rw [← (measurePreserving_add_left volume x).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft x) (fun w => ‖f w - f x‖ₑ) D]
  apply lintegral_mono_set
  intro z hz
  have hh : dist (x+z) y < r := hz
  have ha := dist_triangle (x+z) y x
  rw [add_comm x z, dist_add_self_left, add_comm z x, dist_comm y] at ha
  rw [mem_ball, dist_zero_right]
  linarith [mem_ball.mp hx]

theorem oscillation (hf : MemLp f 4 volume) (S : Set Plane)
    (hb : ∀ z ∈ ball (0 : Plane) (2*r), (∫⁻ x in S, ‖diff f z x‖ₑ) ≤ B) :
    (∫⁻ x in S, ∫⁻ z in ball (0 : Plane) (2*r), ‖diff f z x‖ₑ) ≤
      B * (4 * volume (ball (0 : Plane) r)) := by
  have h : AEMeasurable (Function.uncurry fun x z => ‖diff f z x‖ₑ)
      ((dx S).prod (dx (ball (0 : Plane) (2*r)))) := by
    have h₁ : AEStronglyMeasurable (fun p : Plane × Plane => f (p.1+p.2))
        (volume.prod volume) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_add _ _)
    have h₂ : AEStronglyMeasurable (fun p : Plane × Plane => f p.1)
        (volume.prod volume) := hf.aestronglyMeasurable.comp_fst
    exact ((h₁.sub h₂).mono_measure (Measure.prod_mono Measure.restrict_le_self
      Measure.restrict_le_self)).eNorm
  have hs : volume (ball (0 : Plane) (2*r)) = 4 * volume (ball (0 : Plane) r) := by
    rw [volume.addHaar_ball_mul_of_pos _ (by norm_num : (0 : ℝ) < 2)]
    norm_num [Plane, Module.finrank_prod]
  unfold dx at h
  rw [lintegral_lintegral_swap h, ← hs, ← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_ball hb

theorem finite_means (hf : MemLp f 4 volume) (hm : MeasurableSet S) (hr : 0 < r)
    (hY : S ⊆ ⋃ y ∈ Y, ball y r)
    (ha : ∀ y ∈ Y, ‖∫ w in ball y r, f w‖ₑ ≤ A * volume (ball (0 : Plane) r))
    (hb : ∀ z ∈ ball (0 : Plane) (2*r), (∫⁻ x in S, ‖diff f z x‖ₑ) ≤ B) :
    eLpNorm f 1 (dx S) ≤ A * volume S + 4 * B := by
  let b := volume (ball (0 : Plane) r)
  have hp : 0 < b := measure_ball_pos volume _ hr
  have ht : b < ⊤ := measure_ball_lt_top
  apply (ENNReal.mul_le_mul_iff_right hp.ne' ht.ne).mp
  rw [dx, eLpNorm_one_eq_lintegral_eNorm (hf.restrict S).aestronglyMeasurable,
    ← lintegral_const_mul' _ _ ht.ne]
  calc
    _ ≤ ∫⁻ x in S, A * b + ∫⁻ z in ball (0 : Plane) (2*r), ‖diff f z x‖ₑ := by
      refine setLIntegral_mono' hm fun x hx => ?_
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hY hx)
      exact (point_mean hf hxy).trans (add_le_add (ha y hy) le_rfl)
    _ = A * b * volume S +
        ∫⁻ x in S, ∫⁻ z in ball (0 : Plane) (2*r), ‖diff f z x‖ₑ := by
      rw [lintegral_add_left measurable_const, setLIntegral_const]
    _ ≤ _ := (add_le_add le_rfl (oscillation hf S hb)).trans_eq (by unfold b; ring)

theorem one_four {v : Field} (S : Set Plane) :
    eLpNorm v 1 (dx S) ≤ eLpNorm v 4 (dx S) * volume S ^ (3/4 : ℝ) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ := dx S) (f := v) (by norm_num : (1 : ℝ≥0∞) ≤ 4) one_pos
  norm_num [dx, Measure.restrict_apply_univ] at h ⊢
  exact h

theorem mean_codes {α : Type} (u : α → Field) (hU : ∀ a, MemLp (u a) 4 volume)
    (hA : A < ⊤) (hu : ∀ a, eLpNorm (u a) 4 volume ≤ A) (hY : Y.Finite) (hr : 0 < r) :
    ∃ (β : Type) (_ : Fintype β) (code : α → β), ∀ a b, code a = code b →
      ∀ y ∈ Y, ‖∫ w in ball y r, (u a - u b) w‖ₑ ≤
        ENNReal.ofReal r * volume (ball (0 : Plane) r) := by
  classical
  let m := volume (ball (0 : Plane) r)
  let D := A * m ^ (3/4 : ℝ)
  have hm : m < ⊤ := measure_ball_lt_top
  have hp : 0 < m := measure_ball_pos volume _ hr
  have hd : D < ⊤ := ENNReal.mul_lt_top hA
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm.ne)
  let G (a : α) (y : Y) := ∫ w in ball (y : Plane) r, u a w
  have hG (a : α) (y : Y) : G a y ∈ closedBall (0 : Vec) D.toReal := by
    rw [mem_closedBall, dist_zero_right, ← ENNReal.ofReal_le_iff_le_toReal hd.ne, ofReal_norm]
    have he := one_four (v := u a) (ball (y : Plane) r)
    rw [Measure.addHaar_ball_center volume (y : Plane), dx, eLpNorm_one_eq_lintegral_eNorm
      ((hU a).restrict _).aestronglyMeasurable] at he
    exact (eNorm_integral_le_lintegral_eNorm _).trans (he.trans (mul_le_mul_left
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hu a)) _))
  let e := r * m.toReal
  have he : 0 < e := mul_pos hr (ENNReal.toReal_pos hp.ne' hm.ne)
  obtain ⟨Z,_,hf,hZ⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Vec) D.toReal)
    (half_pos he)
  have hex (a : α) (y : Y) : ∃ z : Z, dist (G a y) z < e/2 := by
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hZ (hG a y))
    exact ⟨⟨z,hz⟩,h⟩
  choose Q hQ using hex
  let _ := hY.fintype
  let _ := hf.fintype
  refine ⟨Y → Z, inferInstance, Q, fun a b hab y hy => ?_⟩
  have h₁ := hQ a ⟨y,hy⟩
  have h₂ := hQ b ⟨y,hy⟩
  rw [hab] at h₁
  have h₃ : dist (G a ⟨y,hy⟩) (G b ⟨y,hy⟩) ≤ e := by
    linarith [dist_triangle_right (G a ⟨y,hy⟩) (G b ⟨y,hy⟩) (Q b ⟨y,hy⟩ : Vec)]
  rw [dist_eq_norm] at h₃
  simp only [Pi.sub_apply]
  rw [integral_sub (ball_integrable (hU a) y r) (ball_integrable (hU b) y r), ← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal h₃).trans_eq (by
    rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_toReal hm.ne])

end Finn.Annulus
