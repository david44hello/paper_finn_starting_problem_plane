-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.EnergyUniqueGronwall

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation

/-! Integral Gronwall on a finite prefix. Only the comparison function
is differentiated. The energy under comparison may have exceptional
time slices, and its inequality is used at every endpoint. -/

/-- Exponential comparison function for finite initial bound A and finite rate C. -/
def energyMajorant (A C : ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (A.toReal * Real.exp (C.toReal * s))

variable {A C : ℝ≥0∞} {s T : ℝ}

theorem energyMajorant_mono (A C : ℝ≥0∞) : Monotone (energyMajorant A C) := by
  intro r s hrs
  unfold energyMajorant
  gcongr

private theorem majorant_eq (hA : A < ⊤) (hC : C < ⊤) (hs : 0 ≤ s) :
    energyMajorant A C s =
      A + ∫⁻ r in Ioo 0 s, C * energyMajorant A C r := by
  let g := fun r : ℝ => A.toReal * Real.exp (C.toReal * r)
  have hd (r : ℝ) : HasDerivAt g (C.toReal * g r) r := by
    have hg : gronwallBound A.toReal C.toReal 0 = g :=
      funext (gronwallBound_ε0 A.toReal C.toReal)
    simpa only [hg, add_zero] using
      (hasDerivAt_gronwallBound A.toReal C.toReal 0 r)
  have hc : Continuous (fun r => C.toReal * g r) := by unfold g; fun_prop
  have hi : IntegrableOn (fun r => C.toReal * g r) (Ioo 0 s) :=
    (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hn (r : ℝ) : 0 ≤ C.toReal * g r := by unfold g; positivity
  have he : (∫ r in Ioo 0 s, C.toReal * g r) = g s - A.toReal := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
        (hc.intervalIntegrable _ _)]
    simp [g]
  have he' : (∫⁻ r in Ioo 0 s, C * energyMajorant A C r) =
      ENNReal.ofReal (∫ r in Ioo 0 s, C.toReal * g r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    simp only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne]
    rfl
  have hpos : 0 ≤ ∫ r in Ioo 0 s, C.toReal * g r := integral_nonneg hn
  conv_rhs => lhs; rw [← ENNReal.ofReal_toReal hA.ne]
  rw [he', ← ENNReal.ofReal_add ENNReal.toReal_nonneg hpos, he, add_sub_cancel]
  rfl

/-- Compare the excess over the exponential with zero. Extend only that
excess by zero past T, so no inequality beyond the prefix is needed. -/
theorem prefix_gronwall {F : ℝ → ℝ≥0∞} (hA : A < ⊤) (hC : C < ⊤)
    (hF : (⨆ r ∈ Icc 0 T, F r) < ⊤)
    (hi : ∀ s ∈ Icc 0 T, F s ≤ A + ∫⁻ r in Ioo 0 s, C * F r) :
    ∀ s ∈ Icc 0 T, F s ≤ energyMajorant A C s := by
  let D := fun r => if r ≤ T then F r - energyMajorant A C r else 0
  have hD (b : ℝ) (_ : 0 < b) : (⨆ r ∈ Icc 0 b, D r) < ⊤ := by
    refine lt_of_le_of_lt (iSup₂_le fun r hr => ?_) hF
    unfold D
    split
    · next h => exact (tsub_le_self).trans (le_biSup F (show r ∈ Icc 0 T from ⟨hr.1, h⟩))
    · exact bot_le
  have hconst (b : ℝ) (_ : 0 < b) : (∫⁻ _r in Ioo 0 b, C) < ⊤ := by
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top
  have hcmp (s : ℝ) (hs : 0 ≤ s) : D s ≤ ∫⁻ r in Ioo 0 s, C * D r := by
    by_cases h : s ≤ T
    · rw [show D s = F s - energyMajorant A C s from ite_eq_left h, tsub_le_iff_left,
        majorant_eq hA hC hs, add_assoc]
      refine (hi s ⟨hs, h⟩).trans (add_le_add le_rfl ?_)
      have hm : Measurable (fun r => C * energyMajorant A C r) := by
        unfold energyMajorant
        fun_prop
      rw [← lintegral_add_left hm]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [← mul_add, show D r = F r - energyMajorant A C r from ite_eq_left (hr.2.le.trans h)]
      exact mul_le_mul_right le_add_tsub _
    · simp [D, h]
  intro s hs
  have hz := EnergyUnique.gronwall_zero (A := fun _ => C) hconst hD hcmp s hs.1
  rw [show D s = F s - energyMajorant A C s from ite_eq_left hs.2] at hz
  exact tsub_eq_zero_iff_le.mp hz

end Finn.Continuation
