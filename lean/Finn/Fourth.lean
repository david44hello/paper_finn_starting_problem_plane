-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Perturbation
public import Finn.EnergyUniqueTesting

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Fourth

open EnergyUnique

variable {Ω : Set Plane} {T : ℝ} {w : Flow} {G : Stress}

def sliceMass (Ω : Set Plane) (w : Flow) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ‖w t y‖ₑ ^ 4 ∂dx Ω

/-- Almost every time slice of a finite energy perturbation has finite
fourth power. The real value used by the restart argument agrees there
with the nonnegative integral. -/
theorem slice_data (hΩ : MeasurableSet Ω) (hz : EnergyClass Ω w T) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (w t) 4 (dx Ω)) ∧
    IntegrableOn (fourth Ω w) (Ioo 0 T) ∧
    (∫⁻ t in Ioo 0 T, ENNReal.ofReal (fourth Ω w t)) =
      eLpNorm (Function.uncurry w) 4 (cylinder Ω 0 T) ^ 4 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h4 := energy_memLp_four hΩ hz
  have hm := hz.1.eNorm.pow_const (4:ℕ)
  have hn : AEMeasurable (sliceMass Ω w) (volume.restrict (Ioo 0 T)) :=
    hm.lintegral_prod_right'
  have heq : eLpNorm (Function.uncurry w) 4 (cylinder Ω 0 T) ^ 4 =
      ∫⁻ t in Ioo 0 T, sliceMass Ω w t := by
    rw [norm_four_pow hz.1, lintegral_prod _ hm]
    rfl
  have hfin := ENNReal.pow_lt_top (n := 4) h4.eLpNorm_lt_top
  rw [heq] at hfin
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (w t) 4 (dx Ω) ∧ fourth Ω w t = (sliceMass Ω w t).toReal := by
    filter_upwards [hz.1.prodMk_left, ae_lt_top' hn hfin.ne] with t ht hlt
    have hpow : eLpNorm (w t) 4 (dx Ω) ^ 4 = sliceMass Ω w t := norm_four_pow ht
    have hne : eLpNorm (w t) 4 (dx Ω) ≠ ⊤ := by
      intro hno
      rw [← hpow,hno] at hlt
      norm_num at hlt
    refine ⟨(memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (lt_top_iff_ne_top.mpr hne), ?_⟩
    rw [fourth, ite_eq_right hne, ← hpow, ENNReal.toReal_pow]
  have hir := integrable_toReal_of_lintegral_ne_top hn hfin.ne
  refine ⟨hgood.mono fun _ h => h.1, hir.congr (hgood.mono fun _ h => h.2.symm), ?_⟩
  rw [heq]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood,ae_lt_top' hn hfin.ne] with t ht hlt
  rw [ht.2, ENNReal.ofReal_toReal hlt.ne]

theorem fourth_integral (hΩ : MeasurableSet Ω) (hT : 0 ≤ T)
    (hz : EnergyClass Ω w T) (hG : MemLp (Function.uncurry G) 2 (cylinder Ω 0 T))
    (htr : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (w t) (G t))
    (he : strainEnergy Ω w G T < ⊤) :
    (∫ t in (0:ℝ)..T, fourth Ω w t) ≤
      ladyConstant.toReal ^ 2 * (strainEnergy Ω w G T).toReal ^ 2 := by
  let M := strainEnergy Ω w G T
  have hsup : ∀ t ∈ Icc 0 T, eLpNorm (w t) 2 (dx Ω) ^ 2 ≤ M :=
    fun t ht => (le_biSup (fun t => eLpNorm (w t) 2 (dx Ω)^2) ht).trans le_self_add
  have hgrad : eLpNorm (Function.uncurry G) 2 (cylinder Ω 0 T)^2 ≤ M :=
    (gradient_le_mass hG).trans le_add_self
  have hineq : eLpNorm (Function.uncurry w) 4 (cylinder Ω 0 T)^4 ≤ ladyConstant^2 * M^2 := by
    refine (lady_spacetime hΩ hz.1 hG htr he hsup).trans ?_
    rw [sq M, ← mul_assoc]
    exact mul_le_mul_right hgrad _
  obtain ⟨_,hi,hI⟩ := slice_data hΩ hz
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 T)] fourth Ω w :=
    ae_of_all _ fun t => by change 0 ≤ fourth Ω w t; unfold fourth; split <;> positivity
  rw [← hI, ← ofReal_integral_eq_lintegral_ofReal hi hn] at hineq
  have htop := ENNReal.mul_lt_top (ENNReal.pow_lt_top (n:=2) ladyConstant_lt_top)
    (ENNReal.pow_lt_top (n:=2) he)
  have h := ENNReal.toReal_mono htop.ne hineq
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow] at h
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  exact h

theorem local_integrability (hΩ : MeasurableSet Ω) (hz : ∀ T > 0, EnergyClass Ω w T) :
    LocallyIntegrableOn (fourth Ω w) (Ici 0) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  refine ⟨Icc 0 (t+1), ?_, ?_⟩
  · exact inter_mem (self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by linarith : t < t+1)))
  · rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact (slice_data hΩ (hz _ (by linarith))).2.1

end Finn.Fourth
