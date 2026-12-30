-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HeatPairIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.HeatPair

open Vorticity FreeLift Adjoint

variable {s t u r : ℝ} {h : Speed} {M R : ℝ → Scalar}

/-! At the terminal time we use a fixed Gaussian law, so the uniform
bound on M suffices for dominated convergence. -/

private theorem rescale_scalar {τ : ℝ} (hτ : 0 < τ) (f : Scalar) :
    (∫ z, heatDensity τ z * f z) =
      ∫ z, heatDensity 1 z * f (Real.sqrt τ • z) := by
  have hscale (z : Plane) : τ * heatDensity τ (Real.sqrt τ • z) = heatDensity 1 z := by
    have hsq : radius (Real.sqrt τ • z) ^ 2 = τ * radius z ^ 2 := by
      simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + z.2 ^ 2)]
      rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hτ.le, mul_add]
    unfold heatDensity
    rw [hsq, show -(τ * radius z ^ 2) / (4 * τ) = -(radius z ^ 2) / (4 * 1) by field_simp]
    field_simp
  have hc := Measure.integral_comp_smul_of_nonneg volume
    (fun z => heatDensity τ z * f z) (Real.sqrt τ) (hR := Real.sqrt_nonneg τ)
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane, Module.finrank_prod],
    Real.sq_sqrt hτ.le] at hc
  rw [← smul_inv_smul₀ hτ.ne' (∫ z, heatDensity τ z * f z), ← hc, ← integral_smul]
  simp_rw [smul_eq_mul, ← mul_assoc τ, hscale]

private def average (h : Speed) (t : ℝ) (M : ℝ → Scalar) (r : ℝ) : ℝ :=
  ∫ z, heatDensity 1 z * M r (Real.sqrt (t-r) • z + (displacement h t r, 0))

private theorem average_eq (h : Speed) (M : ℝ → Scalar) (hrt : r < t) :
    average h t M r = ∫ x, K h t r x * M r x := by
  rw [← integral_add_right_eq_self (fun x => K h t r x * M r x) (displacement h t r, 0)]
  simp only [K_eq, add_sub_cancel_right]
  exact (rescale_scalar (sub_pos.mpr hrt) (fun z => M r (z + (displacement h t r, 0)))).symm

private theorem terminal (h : Speed) (t : ℝ) (M : ℝ → Scalar) :
    average h t M t = M t 0 := by
  simp [average, displacement, show ((0, 0) : Plane) = 0 from rfl,
    integral_mul_const, integral_heatDensity one_pos]

private theorem Data.cont_average (D : Data s t h M R) :
    ContinuousOn (average h t M) (Icc s t) := by
  obtain ⟨C, hC⟩ := D.bound
  have hi : Integrable (heatDensity 1) :=
    Integrable.of_integral_ne_zero ((integral_heatDensity one_pos).trans_ne one_ne_zero)
  let y := fun r (z : Plane) => Real.sqrt (t-r) • z + (displacement h t r, 0)
  refine continuousOn_of_dominated
    (F := fun r z => heatDensity 1 z * M r (y r z))
    (bound := fun z => heatDensity 1 z * C) ?_ ?_ (hi.mul_const _) ?_
  · intro r hr
    have hc : Continuous (y r) := by
      have hs : Continuous (fun _ : Plane => Real.sqrt (t-r)) := continuous_const
      exact (hs.smul (continuous_id (X := Plane))).add
        (continuous_const (y := ((displacement h t r, 0) : Plane)))
    exact ((continuous_heatDensity 1).mul ((D.smooth r hr).continuous.comp hc)).aestronglyMeasurable
  · intro r hr
    refine ae_of_all _ fun z => ?_
    have hp := heatDensity_nonneg one_pos z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hC r hr _).1 hp
  · refine ae_of_all _ fun z => ?_
    have hd := continuous_displacement D.cont_h t
    have hc : Continuous (fun r => (r, y r z)) := continuous_id.prodMk
      (((continuous_const.sub continuous_id).sqrt.smul continuous_const).add
        (hd.prodMk continuous_const))
    have hs : MapsTo (fun r => (r, y r z)) (Icc s t) (Icc s t ×ˢ univ) :=
      fun _ hr => ⟨hr, mem_univ _⟩
    exact continuousOn_const.mul (D.cont.comp hc.continuousOn hs)

/-- Scalar Duhamel formula for the integrated time equation with bounded
spatial derivatives and a time-integrable forcing bound. -/
theorem duhamel (D : Data s t h M R) : Formula s t h M R := by
  let F := fun r => ∫ x, K h t r x * R r x
  have hi : IntegrableOn F (Ioo s t) := D.int_force.integral_prod_left
  have hc : ContinuousOn (fun u => ∫ r in Ioo s u, F r) (Icc s t) := by
    have hi' : IntegrableOn F (Icc s t) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      exact hi
    exact (intervalIntegral.continuousOn_primitive hi').congr
      (fun _ _ => integral_Ioc_eq_integral_Ioo.symm)
  let A := ∫ x, K h t s x * M s x
  have he : EqOn (average h t M) (fun u => A + ∫ r in Ioo s u, F r) (Ioo s t) :=
    fun _ hu => (average_eq h M hu.2).trans (D.before hu.1.le hu.2)
  have he' := he.of_subset_closure D.cont_average (continuousOn_const.add hc)
    Ioo_subset_Icc_self (by rw [closure_Ioo D.lt.ne])
  have ht := he' (right_mem_Icc.mpr D.lt.le)
  rw [terminal] at ht
  simpa only [A, F, K_eq, Formula] using ht

theorem target : Target := fun D => duhamel D

end Finn.HeatPair
