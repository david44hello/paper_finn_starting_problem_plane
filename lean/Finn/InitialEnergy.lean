-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Perturbation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.InitialEnergy

theorem zero_energy (Ω : Set Plane) (w : Flow) (G : Stress) (f : Field)
    (hi : w 0 =ᵐ[dx Ω] f) :
    (strainEnergy Ω w G 0).toReal = initialSize Ω f ^ 2 := by
  have h0 : eLpNorm (w 0) 2 (dx Ω) = eLpNorm f 2 (dx Ω) :=
    eLpNorm_congr_ae hi
  simp [strainEnergy, initialSize, Icc_self, h0, ENNReal.toReal_pow]

private lemma matrixSize_sq_bound (A : Tensor) :
    ENNReal.ofReal (matrixSize A ^ 2) ≤ ‖A‖ₑ ^ 2 + ‖A‖ₑ ^ 2 := by
  have h : matrixSize A ^ 2 ≤ ‖A‖ ^ 2 + ‖A‖ ^ 2 := by
    rw [matrixSize, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm A 0) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm A 1) 2)
  have hcoe (r : ℝ≥0) : ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) := by
    simp
  have hA : ENNReal.ofReal ‖A‖ = ‖A‖ₑ := hcoe ‖A‖₊
  calc
    ENNReal.ofReal (matrixSize A ^ 2) ≤
        ENNReal.ofReal (‖A‖ ^ 2 + ‖A‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal h
    _ = ‖A‖ₑ ^ 2 + ‖A‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), hA]

private lemma lintegral_enorm_sq_finite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → Tensor} (hf : MemLp f 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) < ⊤ := by
  have hpow (n : ℕ) (hn : (n : ℝ≥0) ≠ 0) :
      eLpNorm f n μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
    have h : eLpNorm f (↑(n : ℝ≥0) : ℝ≥0∞) μ ^ ((n : ℝ≥0) : ℝ) =
        ∫⁻ x, ‖f x‖ₑ ^ ((n : ℝ≥0) : ℝ) ∂μ := by
      apply eLpNorm_nnreal_pow_eq_lintegral <;>
        first | exact hn | exact hf.aestronglyMeasurable
    simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using h
  have h2 : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using hpow 2 (by norm_num)
  rw [← h2, sq]
  exact ENNReal.mul_lt_top hf.eLpNorm_lt_top hf.eLpNorm_lt_top

private lemma finite_gradient (Ω : Set Plane) (G : Stress) (T : ℝ)
    (hg : MemLp (Function.uncurry G) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω))) :
    (∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (matrixSize (G t y) ^ 2) ∂dx Ω) < ⊤ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let : SigmaFinite (dx Ω) := by
    unfold dx
    infer_instance
  let R : ℝ × Plane → ℝ≥0∞ := fun p => ‖Function.uncurry G p‖ₑ ^ 2
  have hm : AEMeasurable (fun p => ‖Function.uncurry G p‖ₑ) (μ.prod (dx Ω)) :=
    hg.aestronglyMeasurable.eNorm
  have hR : AEMeasurable R (μ.prod (dx Ω)) := by
    simp only [R, sq]
    exact hm.mul hm
  have hfin : (∫⁻ p, R p ∂μ.prod (dx Ω)) < ⊤ :=
    lintegral_enorm_sq_finite hg
  have hsum : (∫⁻ p, R p + R p ∂μ.prod (dx Ω)) < ⊤ := by
    rw [lintegral_add_left' hR]
    exact ENNReal.add_lt_top.mpr ⟨hfin, hfin⟩
  have hRR : AEMeasurable (fun p => R p + R p) (μ.prod (dx Ω)) :=
    hR.add hR
  rw [lintegral_prod _ hRR] at hsum
  refine lt_of_le_of_lt ?_ hsum
  apply lintegral_mono
  intro t
  apply lintegral_mono
  intro y
  exact matrixSize_sq_bound (G t y)

theorem finite_strain (Ω : Set Plane) (w : Flow) (G : Stress) (T : ℝ)
    (he : EnergyClass Ω w T)
    (hg : MemLp (Function.uncurry G) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω))) :
    strainEnergy Ω w G T < ⊤ := by
  unfold strainEnergy
  refine ENNReal.add_lt_top.mpr ⟨?_, finite_gradient Ω G T hg⟩
  let M := ⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (w t) 2 (dx Ω)
  have hM : M < ⊤ := he.2.1
  have hM2 : M ^ 2 < ⊤ := by
    rw [sq]
    exact ENNReal.mul_lt_top hM hM
  refine lt_of_le_of_lt ?_ hM2
  refine iSup_le fun t => iSup_le fun ht => ?_
  have ht' : eLpNorm (w t) 2 (dx Ω) ≤ M := by
    unfold M
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  exact pow_le_pow_left₀ (by positivity) ht' 2

end Finn.InitialEnergy
