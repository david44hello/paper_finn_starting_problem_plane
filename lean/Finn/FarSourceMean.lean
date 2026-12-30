-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Separate the time pairings in the mean equation. The identity for m
only involves the velocity on the annulus. No joint space-time regularity
of the chosen stream or divergence primitive is needed. -/

variable {ζ ρ : Scalar} {I : Set ℝ} {h : Speed} {v B : Flow} {F : Stress}
  {ψ : ℝ → Scalar} {p C : ℝ≥0∞} {K Ω : Set Plane} {D : ℝ}

theorem curl_mass_le (hc : Cutoff ζ D) (hp : 1 ≤ p) {u : Field}
    (hu : MemLp u p (dx annulus)) :
    ‖∫ y, curlTerm (u y) ζ y ∂dx annulus‖ₑ ≤
      factor 1 p * (ENNReal.ofReal (2 * D) * eLpNorm u p (dx annulus)) := by
  have hm := measurable_curl hu.aestronglyMeasurable hc.mask.smooth
  have hd := hc.pos
  have he : eLpNorm (fun y => curlTerm (u y) ζ y) p (dx annulus) ≤
      ENNReal.ofReal (2 * D) * eLpNorm u p (dx annulus) := by
    rw [← eLpNorm_norm u hu.aestronglyMeasurable, ← Real.eNorm_of_nonneg
      (show 0 ≤ 2 * D by positivity), ← eLpNorm_const_smul]
    apply eLpNorm_mono_real hm
    intro y
    change |curlTerm (u y) ζ y| ≤ 2 * D * ‖u y‖
    by_cases hy : y ∈ band
    · exact (curl_bound (u y) (hc.derivatives y hy).first).trans_eq (by ring)
    obtain ⟨_, hh⟩ := hc.mask.const_off hy
    simp only [curlTerm, fun i => (Dx_zero hh i).eq_of_nhds, mul_zero, Finset.sum_const_zero,
      abs_zero]
    positivity
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm hm, mul_comm]
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm).trans (mul_le_mul_left he _)

theorem Equations.mass_mem (he : Equations I ζ ρ h v F ψ B) (hI : MeasurableSet I)
    (ho : annulus ⊆ Ω) (hp : 1 ≤ p) (hf : p < ⊤)
    (hv : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict I).prod (dx Ω)))
    (hu : (⨆ s ∈ I, eLpNorm (v s) p (dx Ω)) < ⊤) :
    MemLp (m ζ v ψ) ⊤ (volume.restrict I) := by
  let μ := (volume.restrict I).prod (dx annulus)
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have : SFinite (dx annulus) := by unfold dx; infer_instance
  have hsub := Measure.restrict_mono_set volume ho
  have hvm : AEStronglyMeasurable (Function.uncurry v) μ :=
    hv.mono_measure (Measure.prod_mono le_rfl hsub)
  have hj (i : Fin 2) : AEStronglyMeasurable
      (fun x : ST => U (v x.1 x.2) i * Dx i ζ x.2) μ := by
    have hc : Continuous (fun z : Vec => U z i) := by
      unfold U
      split_ifs <;> fun_prop
    exact (hc.comp_aestronglyMeasurable hvm).mul
      ((smooth_Dx he.mask.smooth i).continuous.comp continuous_snd).aestronglyMeasurable
  have hc : AEStronglyMeasurable (fun x : ST => curlTerm (v x.1 x.2) ζ x.2) μ := by
    simp only [curlTerm, Fin.sum_univ_two]
    exact (hj 0).add (hj 1)
  have hm : AEStronglyMeasurable (m ζ v ψ) (volume.restrict I) :=
    hc.integral_prod_right'.neg.congr (ae_restrict_of_forall_mem hI fun s hs => (he.mass s hs).symm)
  obtain ⟨D,hD,hd⟩ := he.mask.derivatives
  have hz : Cutoff ζ D := ⟨he.mask,hD,hd⟩
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, eLpNorm_exponent_top hm]
  refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_eNorm_bound ?_)
    (ENNReal.mul_lt_top (factor_lt le_rfl hp hf) (ENNReal.mul_lt_top
      (show ENNReal.ofReal (2*D) < ⊤ from ENNReal.ofReal_lt_top) hu))
  filter_upwards [ae_restrict_mem hI] with s hs
  have hs' := le_biSup (fun s => eLpNorm (v s) p (dx Ω)) hs
  have hm' := (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr (hs'.trans_lt hu)
  rw [he.mass s hs, eNorm_neg]
  exact (curl_mass_le hz hp (hm'.mono_measure hsub)).trans
    (mul_le_mul_right (mul_le_mul_right ((eLpNorm_mono_measure _ hsub).trans hs') _) _)

/-- The separate integrability assertions rule out an equality arising
from the convention for an undefined Bochner integral. -/
def MeanIdentity (I : Set ℝ) (ζ : Scalar) (h : Speed) (v : Flow) (F : Stress)
    (ψ : ℝ → Scalar) : Prop :=
  ∀ η, TimeTest I η →
    Integrable (fun s => η s * gHat ζ h v F s) ∧
    Integrable (fun s => deriv η s * m ζ v ψ s) ∧
    (∫ s, η s * gHat ζ h v F s) = ∫ s, deriv η s * m ζ v ψ s

theorem Equations.separate (he : Equations I ζ ρ h v F ψ B)
    (hm : MemLp (m ζ v ψ) ⊤ (volume.restrict I)) : MeanIdentity I ζ h v F ψ := by
  intro η ht
  have hd := ht.derivative
  have hi : MemLp (deriv η) 1 (volume.restrict I) :=
    hd.1.continuous.memLp_of_hasCompactSupport hd.2.1
  have hs : Function.support (fun s => deriv η s * m ζ v ψ s) ⊆ I :=
    fun _ ha => hd.2.2 (subset_tsupport _ (left_ne_zero_of_mul ha))
  have hb := (integrableOn_iff_integrable_of_support_subset hs).mp
    (memLp_one_iff_integrable.mp (hi.mul hm))
  have hh := he.mean η ht
  have ha : Integrable (fun s => η s * gHat ζ h v F s) := by
    simpa only [sub_add_cancel] using hh.1.fun_add hb
  exact ⟨ha, hb, sub_eq_zero.mp ((integral_sub ha hb).symm.trans hh.2)⟩

theorem LinearResult.mean_split {P : Trajectory} {T : Evolution} {E : Field}
    (hr : LinearResult K T E P ζ ρ ψ B C) (hK : Body K) (hp : P.Solution K T E) :
    MeanIdentity P.I ζ P.h P.v P.F ψ :=
  hr.separate (hr.mass_mem (time_measurable hp.2.2.1) (annulus_sub hK hp.1)
    (by norm_num : (1 : ℝ≥0∞) ≤ 4) (by norm_num) hp.2.2.2.1 hp.2.2.2.2.2.2.1)

theorem EnergyResult.mean_split {P : EnergyData} {S : ℝ≥0∞}
    (hr : EnergyResult K P ζ ρ ψ B S C) (hK : Body K) (hp : P.Valid K) :
    MeanIdentity (Ioo 0 P.T) ζ P.h P.z P.f ψ := by
  have hz := hp.2.2.2.2.2.1
  exact hr.separate (hr.mass_mem measurableSet_Ioo (annulus_sub hK hp.1)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hz.1
    (lt_of_le_of_lt (iSup₂_le fun s hi => le_biSup
      (fun t => eLpNorm (P.z t) 2 (dx (exterior K P.a))) (Ioo_subset_Icc_self hi)) hz.2.1))

end Finn.FarSource
