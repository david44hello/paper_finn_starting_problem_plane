-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestSources
public import Finn.CapacityPotential

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

open Capacity _root_.Finn.Geometry

variable {Ω : Set Plane} {r a s t : ℝ} {u e : Flow} {P : Cut} {g : Field} {h : Speed}

/-- The size of a fixed smooth cutoff may enter the majorant for continuity.
No uniform dependence on the size of the body is needed here. -/
theorem free_bounded (hg : SmoothTest Ω g) (h : Speed) (t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≥ 0, ∀ y, ‖freeAdjoint h t s g y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun s hs y => ?_⟩
  rcases hs.eq_or_lt with hz|hp
  · subst s
    simpa [freeAdjoint] using hM y
  have := Adjoint.probability_heatMeasure hp
  rw [Adjoint.freeAdjoint_eq_average hp]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => hM _)).trans_eq ?_
  simp

private theorem primitive_bound (hP : P.Valid a r u) (hs : s ∈ Icc 0 r)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖u s y‖ ≤ M) (y : Plane) :
    ‖P.ψ s y‖ ≤ (2 * M) * ‖y‖ := by
  have hd : ∀ x, ‖fderiv ℝ (P.ψ s) x‖ ≤ 2 * M := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have he : z = z.1 • axis 0 + z.2 • axis 1 := by ext <;> simp [axis]
    have h (i : Fin 2) (c : ℝ) (hc : ‖c‖ ≤ ‖z‖) :
        ‖c • fderiv ℝ (P.ψ s) x (axis i)‖ ≤ ‖z‖ * M := by
      rw [norm_smul]
      apply mul_le_mul hc _ (norm_nonneg _) (norm_nonneg _)
      exact (norm_Dx_le (P.ψ s) i x).trans ((hP.represents s hs) ▸ hb x)
    conv_lhs => rw [he, map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans ((add_le_add (h 0 _ (norm_fst_le z))
      (h 1 _ (norm_snd_le z))).trans_eq (by ring))
  have hl : LipschitzWith ⟨2 * M, by positivity⟩ (P.ψ s) :=
    lipschitzWith_of_nnNorm_fderiv_le ((hP.spatial s hs).differentiable (by simp)) hd
  simpa only [hP.normalized s hs, dist_zero_right, NNReal.coe_mk] using! hl.dist_le_mul y 0

private theorem error_formula (hP : P.Valid a r u) (hs : s ∈ Icc 0 r) (y : Plane) :
    P.error u s y = (1 - P.χ y) • u s y - P.ψ s y • streamVelocity P.χ y := by
  have hd := fderiv_mul (hP.smooth.differentiable (by simp) y)
    ((hP.spatial s hs).differentiable (by simp) y)
  change u s y - streamVelocity (P.χ * P.ψ s) y = _
  rw [← hP.represents s hs]
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, hd] <;> ring

/-- A single L² majorant for all slices of the correction, obtained from
the normalization of the primitive and the compact transition region. -/
theorem error_majorant (hg : SmoothTest Ω g)
    (hP : P.Valid a r (fun s => freeAdjoint h t s g)) :
    ∃ B : Plane → ℝ, MemLp B 2 (dx Ω) ∧ ∀ s ∈ Icc 0 r, ∀ y,
      ‖P.error (fun s => freeAdjoint h t s g) s y‖ ≤ ‖B y‖ := by
  let u := fun s => freeAdjoint h t s g
  obtain ⟨M, hM, hm⟩ := free_bounded hg h t
  let S := closedDisk (Real.sqrt a)
  have hS : IsCompact S := isCompact_closedDisk _
  let B := fun y => ‖1 - P.χ y‖ * M + 2 * M * ‖y‖ * ‖streamVelocity P.χ y‖
  have hb : Continuous B :=
    ((continuous_const.sub hP.smooth.continuous).norm.mul continuous_const).add
      ((continuous_const.mul continuous_norm).mul (smooth_streamVelocity hP.smooth).continuous.norm)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨S.indicator (fun _ => C), (memLp_indicator_const 2
    hS.measurableSet.nullMeasurableSet C (Or.inr hS.measure_lt_top.ne)).restrict Ω, ?_⟩
  intro s hs y
  by_cases hy : y ∈ S
  · rw [error_formula hP hs, indicator_of_mem hy]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hm' := hm s hs.1
    exact (add_le_add (mul_le_mul_of_nonneg_left (hm' y) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (primitive_bound hP hs hM hm' y) (norm_nonneg _))).trans
      ((le_abs_self (B y)).trans ((hC y hy).trans (le_abs_self C)))
  · have ho : IsOpen {z : Plane | Real.sqrt a < radius z} :=
      isOpen_lt continuous_const (by unfold radius; fun_prop)
    have he : P.χ * P.ψ s =ᶠ[𝓝 y] P.ψ s := by
      filter_upwards [ho.mem_nhds (show Real.sqrt a < radius y from lt_of_not_ge hy)] with z hz
      simp [hP.outer z (le_of_lt hz)]
    have he' : P.phi s y = u s y := by
      change P.phi s y = freeAdjoint h t s g y
      rw [← hP.represents s hs]
      simp only [Cut.phi, streamVelocity, Dx, he.fderiv_eq]
    change ‖u s y - P.phi s y‖ ≤ _
    rw [he', sub_self, norm_zero]
    exact norm_nonneg _

/-- Quantitative bounds on the majorant do not enter this result. -/
structure Regularity (Ω : Set Plane) (r : ℝ) (u : Flow) : Prop where
  meas : AEStronglyMeasurable (Function.uncurry u) (cylinder Ω r)
  bounded : (⨆ s ∈ Icc 0 r, eLpNorm (u s) 2 (dx Ω)) < ⊤
  grad : MemLp (Function.uncurry (fun s => Finn.grad (u s))) 2 (cylinder Ω r)
  weak : ∀ v : Field, MemLp v 2 (dx Ω) →
    ContinuousOn (fun s => pairing Ω (u s) v) (Icc 0 r)

theorem Regularity.mem (hu : Regularity Ω r u) (hs : s ∈ Icc 0 r) :
    MemLp (u s) 2 (dx Ω) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  exact lt_of_le_of_lt (le_biSup (fun t => eLpNorm (u t) 2 (dx Ω)) hs) hu.bounded

theorem error_regular (hr : 0 < r) (hP : P.Valid a r u)
    {B : Plane → ℝ} (hB : MemLp B 2 (dx Ω))
    (hb : ∀ s ∈ Icc 0 r, ∀ y, ‖P.error u s y‖ ≤ ‖B y‖)
    (hg : ∀ i, MemLp (Function.uncurry (fun s => Dx i (P.error u s))) 2 (cylinder Ω r)) :
    Regularity Ω r (P.error u) ∧ MemLp (Function.uncurry (P.error u)) 2 (cylinder Ω r) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hm := error_meas (Ω := Ω) hr hP
  refine ⟨⟨hm, ?_, memLp_pi_iff.mpr hg, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (iSup₂_le fun s hs =>
      eLpNorm_mono (hP.smooth_error hs).continuous.aestronglyMeasurable (hb s hs))
      hB.eLpNorm_lt_top
  · intro v hv
    apply continuousOn_of_dominated (bound := fun y => ‖B y‖ * ‖v y‖)
      _ _ (hB.norm.integrable_mul hv.norm)
    · exact ae_of_all _ fun y => (hP.time y).choose_spec.continuousOn.inner continuousOn_const
    · exact fun s hs => (hP.smooth_error hs).continuous.aestronglyMeasurable.inner
        hv.aestronglyMeasurable
    · exact fun s hs => ae_of_all _ fun y => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hb s hs y) (norm_nonneg _))
  · apply (hB.comp_snd (volume.restrict (Ioo 0 r))).of_le hm
    filter_upwards [lift_ae (Ω := Ω) (r := r) (ae_restrict_mem measurableSet_Ioo)] with p hp
    exact hb p.1 (Ioo_subset_Icc_self hp) p.2

end Finn.EnergyTest
