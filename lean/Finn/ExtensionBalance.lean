-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ExtensionLimit
public import Finn.ExtensionLocal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

open Adjoint

/-! ## From the finite heat balance to the full dissipation

We prove decay of the whole-plane heat flow in L² for arbitrary L² data.
The L² contraction controls the approximation error uniformly in the lag.
The L¹-L² estimate gives decay for the compactly supported approximants.
-/

variable {u : Field} {τ : ℝ}

private theorem eLpNorm_two (hu : MemLp u 2 volume) :
    eLpNorm u 2 volume = (∫⁻ y, ‖u y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num) hu.aestronglyMeasurable

private theorem eLpNorm_heat_two (hu : MemLp u 2 volume) (hτ : 0 < τ) :
    eLpNorm (heat u τ) 2 volume = (∫⁻ y, ‖heat u τ y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hc : Continuous (heat u τ) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (continuousAt_heat hu hτ y).comp' (continuousAt_const.prodMk_nhds continuousAt_id)
  simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hc.aestronglyMeasurable

private theorem heat_dom (u : Field) (x : Plane) :
    ‖heat u τ x‖ₑ ≤ ∫⁻ z, ‖u z‖ₑ * ‖heatDensity τ (x - z)‖ₑ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z => ?_)
  rw [eNorm_smul, mul_comm]

private theorem density_one (hτ : 0 < τ) :
    (∫⁻ z, ‖heatDensity τ z‖ₑ) = 1 := by
  have hi : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity hτ]; exact one_ne_zero)
  simp_rw [Real.eNorm_eq_ofReal (heatDensity_nonneg hτ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (heatDensity_nonneg hτ)),
    integral_heatDensity hτ, ENNReal.ofReal_one]

private theorem density_two (hτ : 0 < τ) :
    (∫⁻ z, ‖heatDensity τ z‖ₑ ^ 2) ≤ ENNReal.ofReal (1 / (4 * Real.pi * τ)) := by
  have hm := heatDensity_memLp hτ
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hd := density_sq_le hτ 0
  rw [integral_sub_left_eq_self (fun z => heatDensity τ z ^ 2) volume 0] at hd
  simp_rw [Real.eNorm_eq_ofReal (heatDensity_nonneg hτ _),
    ← ENNReal.ofReal_pow (heatDensity_nonneg hτ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hd

/-- The heat kernel contracts L² even when u is merely a.e. measurable. -/
theorem heat_contraction (hu : MemLp u 2 volume) (hτ : 0 < τ) :
    eLpNorm (heat u τ) 2 volume ≤ eLpNorm u 2 volume := by
  let v := hu.aemeasurable.mk u
  have he : u =ᵐ[volume] v := hu.aemeasurable.ae_eq_mk
  have hv : Measurable v := hu.aemeasurable.measurable_mk
  have heq : heat u τ = heat v τ := by
    funext y
    exact integral_congr_ae (he.mono fun z hz => congrArg (heatDensity τ (y-z) • ·) hz)
  have hy := convolution_two volume volume (continuous_heatDensity τ).measurable.eNorm hv.eNorm
  rw [density_one hτ, one_mul] at hy
  rw [heq, eLpNorm_congr_ae he, eLpNorm_heat_two (hu.ae_eq he) hτ, eLpNorm_two (hu.ae_eq he)]
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun y => pow_le_pow_left ?_ 2)
    (by norm_num)) hy
  refine (heat_dom v y).trans_eq ?_
  rw [← lintegral_sub_left_eq_self (fun z => ‖v z‖ₑ * ‖heatDensity τ (y - z)‖ₑ) y]
  simp only [sub_sub_cancel, mul_comm]

/-- L¹ to L² smoothing for suitable approximants. -/
theorem heat_l1_l2 (hu : MemLp u 2 volume) (hm : Measurable u) (hτ : 0 < τ) :
    eLpNorm (heat u τ) 2 volume ≤
      (∫⁻ z, ‖u z‖ₑ) * ENNReal.ofReal (1 / (4 * Real.pi * τ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_heat_two hu hτ]
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun y => pow_le_pow_left (heat_dom u y) 2)
    (by norm_num)) ?_
  exact (convolution_two volume volume hm.eNorm (continuous_heatDensity τ).measurable.eNorm).trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow (density_two hτ) (by norm_num)) _)

private theorem heat_add_error {v : Field} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hτ : 0 < τ) : eLpNorm (heat u τ) 2 volume ≤
      eLpNorm (u - v) 2 volume + eLpNorm (heat v τ) 2 volume := by
  have he : heat u τ = heat (u - v) τ + heat v τ := by
    funext x
    rw [Pi.add_apply, heat, heat, heat, ← integral_add
      (integrable_heat (hu.sub hv) hτ x) (integrable_heat hv hτ x)]
    simp only [Pi.sub_apply, smul_sub, sub_add_cancel]
  rw [he]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (heat_contraction (hu.sub hv) hτ) le_rfl)

/-- Strong L² decay, with no L¹ assumption on the initial datum. -/
theorem heat_l2_tendsto (hu : MemLp u 2 volume) :
    Tendsto (fun τ => eLpNorm (heat u τ) 2 volume) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hδ := ENNReal.half_pos hε.ne'
  obtain ⟨v, hvc, hsub, hcont, hv⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) hδ.ne'
  have hi : Integrable v volume := hcont.integrable_of_hasCompactSupport hvc
  have hm : (∫⁻ z, ‖v z‖ₑ) ≠ ⊤ := hi.2.ne
  have ht : Tendsto (fun τ : ℝ => 1 / (4 * Real.pi * τ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
  have hlim : Tendsto (fun τ => (∫⁻ z, ‖v z‖ₑ) *
      ENNReal.ofReal (1 / (4 * Real.pi * τ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hm (by norm_num : (0 : ℝ) < 1/2)).comp
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ENNReal.tendsto_nhds_zero.mp hlim _ hδ]
    with τ hτ hs
  exact (heat_add_error hu hv hτ).trans ((add_le_add hsub
    ((heat_l1_l2 hv hcont.measurable hτ).trans hs)).trans_eq (ENNReal.add_halves ε))

/-- Classical energy identity for the ordinary heat equation on a finite
interval, before making any assertion about long-time behavior. -/
def HeatBalance (u : Field) : Prop :=
  ∀ R : ℝ, 0 < R → eLpNorm (heat u R) 2 volume ^ 2 +
    2 * (∫⁻ τ in Ioo (0 : ℝ) R, ∫⁻ x, ENNReal.ofReal (matrixSize (grad (heat u τ) x) ^ 2)) =
      eLpNorm u 2 volume ^ 2

/-- Exhaust positive lags by finite intervals. The terminal energy
vanishes by the L² decay just proved. -/
theorem HeatBalance.energy (hb : HeatBalance u) (hu : MemLp u 2 volume) : HeatEnergy u := by
  let d := fun τ => ∫⁻ x, ENNReal.ofReal (matrixSize (grad (heat u τ) x) ^ 2)
  let S := fun n : ℕ => Ioo (0 : ℝ) (n : ℝ)
  have hm : Monotone S := fun _ _ h _ hy => ⟨hy.1, hy.2.trans_le (Nat.cast_le.mpr h)⟩
  have he : (⋃ n, S n) = Ioi 0 := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact ⟨n, hx, hn⟩
  have hlim : Tendsto (fun n => ∫⁻ τ in S n, d τ) atTop (𝓝 (∫⁻ τ in Ioi (0 : ℝ), d τ)) := by
    rw [← he, setLIntegral_iUnion_of_directed d hm.directed_le]
    exact tendsto_atTop_iSup (fun _ _ hn => lintegral_mono_set (hm hn))
  have h0 := ((heat_l2_tendsto hu).comp tendsto_natCast_atTop_atTop).ennrpow_const 2
  simp only [Function.comp_def, ENNReal.rpow_two, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h0
  have ht := h0.add (ENNReal.Tendsto.const_mul (a := 2) hlim (Or.inr (by norm_num)))
  rw [zero_add] at ht
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (hb n (by exact_mod_cast hn)).symm

theorem HeatBalance.past_energy (hb : HeatBalance u) (hu : MemLp u 2 volume) :
    (∫⁻ t in Iio (0 : ℝ), ∫⁻ y, ENNReal.ofReal (matrixSize (past u t y) ^ 2)) =
      2 * eLpNorm u 2 volume ^ 2 :=
  Extension.past_energy (hb.energy hu)

end Finn.Extension
