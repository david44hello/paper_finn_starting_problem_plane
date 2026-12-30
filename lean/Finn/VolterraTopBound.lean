-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraSolve

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraTop
open Window

open VolterraSolve

/-! Bounded data for the diagonal Volterra equation. Solve for t^(-1/2) v(t).
The factor (u/t)^(1/2) preserves the kernel estimate and the *unweighted*
velocity then has a uniform bound on every finite time interval. -/

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : ℝ → ℝ → Y →L[ℝ] Y} {g y : ℝ → Y} {k C : ℝ}

private def scaled (A : ℝ → ℝ → Y →L[ℝ] Y) (t u : ℝ) : Y →L[ℝ] Y :=
  (t ^ (-(1/2:ℝ)) * u ^ (1/2:ℝ)) • A t u

private def datum (g : ℝ → Y) (t : ℝ) : Y :=
  t ^ (-(1/2:ℝ)) • g t

private def unscale (y : ℝ → Y) (t : ℝ) : Y :=
  t ^ (1/2:ℝ) • y t

private theorem scaled_bound (hK : KernelBound A C) : KernelBound (scaled A) C := by
  intro t u hu x
  have hu' := hu.1
  have ht := hu'.trans hu.2
  change ‖(t ^ (-(1/2:ℝ)) * u ^ (1/2:ℝ)) • A t u x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hK t u hu x)
  rw [Real.rpow_neg ht.le, inv_mul_le_iff₀ (by positivity), mul_one]
  exact Real.rpow_le_rpow hu'.le hu.2.le (by norm_num)

private theorem unscale_action (A : ℝ → ℝ → Y →L[ℝ] Y) (y : ℝ → Y) (t : ℝ)
    (ht : 0 < t) (u : ℝ) :
    A t u (unscale y u) = t ^ (1/2:ℝ) • scaled A t u (y u) := by
  change A t u (u ^ (1/2:ℝ) • y u) =
    t ^ (1/2:ℝ) • (t ^ (-(1/2:ℝ)) * u ^ (1/2:ℝ)) • A t u (y u)
  rw [map_smul, smul_smul, ← mul_assoc, Real.rpow_neg ht.le,
    mul_inv_cancel₀ (by positivity), one_mul]

private theorem unscale_solution (hy : Solution (scaled A) (datum g) y) :
    Solution A g (unscale y) := by
  have he := unscale_action A y
  refine ⟨(show Measurable (fun t : ℝ => t ^ (1/2:ℝ)) by fun_prop).stronglyMeasurable.smul
    hy.meas, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨M, hM, hm⟩ := hy.bound k hk
    refine ⟨k ^ (1/2:ℝ) * M, by positivity, ?_⟩
    intro t ht
    have ht' := ht.1
    rw [unscale, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow ht'.le ht.2 (by norm_num))
      (hm t ht) (by positivity) (by positivity)
  · intro t ht
    simp_rw [he t ht]
    exact (hy.integrable t ht).smul (t ^ (1/2:ℝ))
  · intro t ht
    simp_rw [he t ht]
    rw [integral_smul, unscale, hy.eqn t ht, smul_add, datum, smul_smul,
      Real.rpow_neg ht.le, mul_inv_cancel₀ (by positivity), one_smul]

private theorem scaled_data {B : ℝ≥0∞} (hc : 0 < C) (hA : Action A) (hg : StronglyMeasurable g)
    (h0 : ∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal C * B) :
    Action (scaled A) ∧ StronglyMeasurable (datum g) ∧
      ∀ t : ℝ, 0 < t → ‖datum g t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · exact (show Measurable (fun p : ℝ × ℝ => p.1 ^ (-(1/2:ℝ)) * p.2 ^ (1/2:ℝ))
      by fun_prop).stronglyMeasurable.smul (hA x)
  · exact (show Measurable (fun t : ℝ => t ^ (-(1/2:ℝ))) by fun_prop).stronglyMeasurable.smul hg
  · intro t ht
    rw [datum, eNorm_smul, Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul hc.le]
    exact (mul_le_mul_right (h0 t ht) _).trans_eq (by ac_rfl)

/-- The unweighted Neumann series itself converges and solves the original
equation. The rescaling cancels term by term at positive times. -/
theorem bounded_series [CompleteSpace Y] {B : ℝ≥0∞} (hc : 0 < C) (hb : B < ⊤)
    (hA : Action A) (hK : KernelBound A C) (hg : StronglyMeasurable g)
    (h0 : ∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal C * B) :
    Solution A g (series A g) ∧ ∀ t : ℝ, 0 < t →
      HasSum (fun n => term A g n t) (series A g t) ∧
      ∀ n, IntegrableOn (fun u => A t u (term A g n u)) (Ioo 0 t) := by
  obtain ⟨hA', hg', hb'⟩ := scaled_data hc hA hg h0
  have hK' := scaled_bound hK
  let z := term (scaled A) (datum g)
  have hterm (n : ℕ) (t : ℝ) (ht : 0 < t) : term A g n t = unscale (z n) t := by
    induction n generalizing t with
    | zero =>
      change g t = t ^ (1/2:ℝ) • t ^ (-(1/2:ℝ)) • g t
      rw [smul_smul, Real.rpow_neg ht.le, mul_inv_cancel₀ (by positivity), one_smul]
    | succ n ih =>
      change (∫ u in Ioo 0 t, A t u (term A g n u)) =
        t ^ (1/2:ℝ) • ∫ u in Ioo 0 t, scaled A t u (z n u)
      rw [← integral_smul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      rw [ih u hu.1, unscale_action A (z n) t ht]
  let y := unscale (series (scaled A) (datum g))
  have hsum (t : ℝ) (ht : 0 < t) : HasSum (fun n => term A g n t) (y t) := by
    simp_rw [fun n => hterm n t ht]
    exact (term_summable hc hb hA' hK' hg' hb' ht).hasSum.const_smul (t ^ (1/2:ℝ))
  have heq (t : ℝ) (ht : 0 < t) : series A g t = y t := (hsum t ht).tsum_eq
  have hy : Solution A g y := unscale_solution (series_solution hc hb hA' hK' hg' hb')
  have he (t : ℝ) : (fun u => A t u (y u)) =ᵐ[volume.restrict (Ioo 0 t)]
      fun u => A t u (series A g u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [heq u hu.1]
  refine ⟨⟨StronglyMeasurable.tsum (term_meas hA hg), ?_,
    fun t ht => (hy.integrable t ht).integrable.congr (he t), ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨M, hM, hm⟩ := hy.bound k hk
    exact ⟨M, hM, fun t ht => by rw [heq t ht.1]; exact hm t ht⟩
  · intro t ht
    rw [heq t ht, hy.eqn t ht, integral_congr_ae (he t)]
  · intro t ht
    refine ⟨by rw [heq t ht]; exact hsum t ht, ?_⟩
    intro n
    refine ((term_integrable hc hb hA' hK' hg' hb' n ht).integrable.smul
      (t ^ (1/2:ℝ))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [hterm n u hu.1, unscale_action A (z n) t ht]
    rfl

/-- The control constant is chosen before the operators, forcing, and mass.
Uniqueness holds in the full weighted class of the original solver. -/
theorem bounded_datum (hk : 0 < k) (hc : 0 < C) :
    ∃ L : ℝ, 0 < L ∧ ∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    ∀ (A : ℝ → ℝ → Y →L[ℝ] Y) (g : ℝ → Y) (B : ℝ≥0∞),
      B < ⊤ → Action A → KernelBound A C → StronglyMeasurable g →
      (∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal C * B) →
      ∃ v, Solution A g v ∧
        (∀ t ∈ Ioc 0 k, ‖v t‖ₑ ≤ ENNReal.ofReal L * B) ∧
        ∀ w, Solution A g w → EqOn v w (Ioi 0) := by
  obtain ⟨L, hl, hL⟩ := Window.volterra hk hc
  refine ⟨L, hl, ?_⟩
  intro Y _ _ _ A g B hb hA hK hg h0
  obtain ⟨hA', hg', hb'⟩ := scaled_data hc hA hg h0
  have hK' := scaled_bound hK
  obtain ⟨y, hy, _⟩ := VolterraSolve.solve Y (scaled A) (datum g) C (C * B.toReal)
    hc (by positivity) hA' hK' hg' (by
      intro t ht
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.ne) (hb' t ht)
      rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        mul_right_comm] at h
      exact h)
  have hv := unscale_solution hy
  refine ⟨_, hv, ?_, fun _ hw => hv.unique hw hc hK⟩
  obtain ⟨M, _, hm⟩ := hy.bound k hk
  have hpre (t : ℝ) (ht : t ∈ Ioc 0 k) :
      ENNReal.ofReal (t ^ (1/2:ℝ)) * ‖y t‖ₑ ≤ ENNReal.ofReal M := by
    have ht' := ht.1
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hm t ht)
  have hcomp : ∀ t ∈ Ioc 0 k,
      ‖y t‖ₑ ≤ ENNReal.ofReal (L * t ^ (-(1/2:ℝ))) * B := by
    refine hL B hb (fun u => ‖y u‖ₑ) ⟨_, ENNReal.ofReal_lt_top, hpre⟩ ?_
    intro t ht
    rw [hy.eqn t ht.1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_add_le _ _).trans (add_le_add (hb' t ht.1)
      ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h := sub_pos.mpr hu.2
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hK' t u hu (y u))
  intro t ht
  have ht' := ht.1
  rw [unscale, eNorm_smul, Real.eNorm_eq_ofReal (by positivity)]
  refine (mul_le_mul_right (hcomp t ht) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_left_comm,
    Real.rpow_neg ht'.le, mul_inv_cancel₀ (by positivity), mul_one]

end Finn.VolterraTop
