-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.Restart

/-! ## Section 6. Time selection and convergence after a restart

Here `g s` is the fourth power of the spatial L⁴ norm at time `s`.
The local PDE estimates enter through `LocalSmoothing`. Use `id` for a real
output and `ENNReal.ofReal` for an extended nonnegative output.
-/

/-- Mass on the unit time interval ending at `t`. -/
abbrev η (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in t - 1..t, g s

/-- Scalar hypotheses from the L⁴ restart, the L⁸ estimate, and the final
L∞ estimate on the last half of the restart interval. -/
def RestartAt {α : Type*} [LE α] (bound : ℝ → α) (g : ℝ → ℝ) (out : ℝ → α)
    (δ C t : ℝ) : Prop :=
  ∀ s ∈ Ioo (t - 1) (t - 1/2), g s ≤ 2 * η g t → g s ≤ δ →
    ∃ M4 M8 : ℝ, 0 ≤ M4 ∧ 0 ≤ M8 ∧
      M4 ≤ C * (g s) ^ (1 / 4 : ℝ) ∧ M8 ≤ C * (M4 + M4 ^ 2) ∧
      out t ≤ bound (C * (M8 + M8 ^ 2))

/-- Only late terminal times and eligible points of the first half-window
are used. The last estimate is required at the terminal time alone. -/
def LocalSmoothing {α : Type*} [LE α] (bound : ℝ → α) (g : ℝ → ℝ) (out : ℝ → α)
    (δ C : ℝ) : Prop :=
  ∀ᶠ t in atTop, RestartAt bound g out δ C t

variable {g : ℝ → ℝ} {δ C : ℝ}

/-- The first half has length `1/2`. Its mean is at most twice the mass
of the whole window. Integrability includes the needed a.e. measurability. -/
theorem exists_restart_time (hg : IntegrableOn g (Ioi 0)) (hg₀ : ∀ s > 0, 0 ≤ g s)
    {t : ℝ} (ht : 4 ≤ t) :
    ∃ s ∈ Ioo (t - 1) (t - 1 / 2), g s ≤ 2 * η g t := by
  have hsub : Ioo (t - 1) (t - 1 / 2) ⊆ Ioc (t - 1) t :=
    fun _ hs => ⟨hs.1, hs.2.le.trans (sub_le_self _ (by norm_num))⟩
  have hpos : Ioc (t - 1) t ⊆ Ioi 0 :=
    fun _ hs => lt_of_le_of_lt (by linarith only [ht] : 0 ≤ t - 1) hs.1
  have hi := hg.mono_set hpos
  have hlen : t - 1 / 2 - (t - 1) = 1 / 2 := by ring
  obtain ⟨s, hs, havg⟩ := exists_le_setAverage
    (by rw [Real.volume_Ioo, hlen]; norm_num)
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (hi.mono_set hsub)
  refine ⟨s, hs, havg.trans ?_⟩
  rw [setAverage_eq, Real.volume_real_Ioo_of_le (by linarith), hlen,
    smul_eq_mul, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, η,
    intervalIntegral.integral_of_le (sub_le_self t zero_le_one)]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hg₀ x (hpos hx))
    (Eventually.of_forall hsub)) (by norm_num)

/-- Both tails tend to zero, and their difference is the moving mass
once the interval lies in the positive half-line. -/
theorem tendsto_eta (hg : IntegrableOn g (Ioi 0)) : Tendsto (η g) atTop (𝓝 0) := by
  have hshift : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have htail : Tendsto (fun t : ℝ => ∫ s in Ioi t, g s) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hdiff := (htail.comp hshift).sub htail
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact intervalIntegral.integral_Ioi_sub_Ioi
    (hg.mono_set (Ioi_subset_Ioi (sub_nonneg.mpr ht))) (sub_le_self t zero_le_one)

/-- On the small-data range, each quadratic step costs at most a factor `2*C`. -/
private theorem step_le {x y : ℝ} (hC : 0 < C) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    C * (x + x ^ 2) ≤ 2 * C * y := by
  calc
    C * (x + x ^ 2) ≤ C * (y + y) :=
      mul_le_mul_of_nonneg_left (add_le_add hxy ((sq_le hx (hxy.trans hy)).trans hxy)) hC.le
    _ = 2 * C * y := by ring

/-- At a fixed terminal time, the selected restart gives an explicit fourth-root
estimate provided the restart and both quadratic steps are in their small ranges. -/
theorem RestartAt.out_le {α : Type*} [Preorder α] {bound : ℝ → α} {out : ℝ → α} {t : ℝ}
    (hloc : RestartAt bound g out δ C t) (hbound : Monotone bound)
    (hg : IntegrableOn g (Ioi 0)) (hg₀ : ∀ s > 0, 0 ≤ g s) (hC : 0 < C)
    (ht : 4 ≤ t) (hδ : 2 * η g t ≤ δ)
    (h4 : C * (2 * η g t) ^ (1 / 4 : ℝ) ≤ 1)
    (h8 : 2 * C ^ 2 * (2 * η g t) ^ (1 / 4 : ℝ) ≤ 1) :
    out t ≤ bound (4 * C ^ 3 * 2 ^ (1 / 4 : ℝ) * (η g t) ^ (1 / 4 : ℝ)) := by
  obtain ⟨s, ⟨hleft, hright⟩, hgs⟩ := exists_restart_time hg hg₀ ht
  have hs : 3 ≤ s := by linarith only [ht, hleft]
  have hs₀ := hg₀ s (by linarith only [hs])
  have hη₀ : 0 ≤ η g t := by linarith only [hs₀, hgs]
  obtain ⟨M4, M8, hM4₀, hM8₀, hM4, hM8, hend⟩ := hloc s ⟨hleft, hright⟩ hgs (hgs.trans hδ)
  have hM4' : M4 ≤ C * (2 * η g t) ^ (1 / 4 : ℝ) :=
    hM4.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs₀ hgs (by norm_num)) hC.le)
  have hM8' : M8 ≤ 2 * C ^ 2 * (2 * η g t) ^ (1 / 4 : ℝ) := by
    refine (hM8.trans (step_le hC hM4₀ hM4' h4)).trans_eq ?_
    ring
  refine hend.trans (hbound ((step_le hC hM8₀ hM8' h8).trans_eq ?_))
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hη₀]
  ring

/-- Decay of the moving mass eventually enforces all three smallness conditions. -/
theorem LocalSmoothing.eventually_out_le {α : Type*} [Preorder α] {bound : ℝ → α}
    {out : ℝ → α} (hloc : LocalSmoothing bound g out δ C) (hbound : Monotone bound)
    (hg : IntegrableOn g (Ioi 0)) (hg₀ : ∀ s > 0, 0 ≤ g s) (hδ : 0 < δ) (hC : 0 < C)
    (hη : Tendsto (η g) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, out t ≤ bound (4 * C ^ 3 * 2 ^ (1 / 4 : ℝ) * (η g t) ^ (1 / 4 : ℝ)) := by
  have htwo : Tendsto (fun t => 2 * η g t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hη.const_mul 2
  have hroot := htwo.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 4)
  have hsmall (K : ℝ) : ∀ᶠ t in atTop, K * (2 * η g t) ^ (1 / 4 : ℝ) ≤ 1 :=
    (hroot.const_mul K).eventually_le_const (by simp)
  filter_upwards [eventually_ge_atTop (4 : ℝ), htwo.eventually_le_const hδ,
    hsmall C, hsmall (2 * C ^ 2), hloc] with t ht hmass h4 h8 hstep
  exact hstep.out_le hbound hg hg₀ hC ht hmass h4 h8

private theorem tendsto_rate (C : ℝ) (hη : Tendsto (η g) atTop (𝓝 0)) :
    Tendsto (fun t => 4 * C ^ 3 * 2 ^ (1 / 4 : ℝ) * (η g t) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have hroot := hη.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 4)
  simpa only [mul_zero] using hroot.const_mul (4 * C ^ 3 * 2 ^ (1 / 4 : ℝ))

/-- Convergence of a nonnegative real output from the local smoothing estimates.
The mass limit can be supplied by `tendsto_eta hg`. -/
theorem tendsto_out {out : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hg₀ : ∀ s > 0, 0 ≤ g s)
    (hδ : 0 < δ) (hC : 0 < C) (hout : 0 ≤ out)
    (hη : Tendsto (η g) atTop (𝓝 0)) (hloc : LocalSmoothing id g out δ C) :
    Tendsto out atTop (𝓝 0) :=
  tendsto_const_nhds.squeeze' (tendsto_rate C hη) (Eventually.of_forall hout)
    (hloc.eventually_out_le monotone_id hg hg₀ hδ hC hη)

/-- Convergence for an extended nonnegative output. This allows infinite
early-time norms. The upper bound becomes finite on the terminal windows. -/
theorem tendsto_out_ennreal {out : ℝ → ℝ≥0∞} (hg : IntegrableOn g (Ioi 0))
    (hg₀ : ∀ s > 0, 0 ≤ g s) (hδ : 0 < δ) (hC : 0 < C)
    (hη : Tendsto (η g) atTop (𝓝 0)) (hloc : LocalSmoothing ENNReal.ofReal g out δ C) :
    Tendsto out atTop (𝓝 0) := by
  have hlim := ENNReal.tendsto_ofReal (tendsto_rate C hη)
  rw [ENNReal.ofReal_zero] at hlim
  exact tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ => bot_le)
    (hloc.eventually_out_le (fun _ _ h => ENNReal.ofReal_le_ofReal h) hg hg₀ hδ hC hη)

end Finn.Restart
