-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HeatPairSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.HeatPair

open Vorticity FreeLift Adjoint

variable {s t u r : ℝ} {h : Speed} {M R : ℝ → Scalar}

/-! The forcing term is integrable all the way up to t. Only the
derivative of the kernel needs truncation at an earlier time u. -/

theorem Joint.of_cont {F : ℝ → Scalar}
    (hc : ContinuousOn (Function.uncurry F) (Ioo s t ×ˢ univ)) : Joint s t F := by
  unfold Joint
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hc.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)

private theorem joint_K {h : ℝ → ℝ} (hh : Continuous h) (s t : ℝ) : Joint s t (K h t) := by
  apply Joint.of_cont
  have hd := continuous_displacement hh t
  simp only [Function.uncurry_def, K_eq, heatDensity, radius]
  intro p hp
  have hpos := sub_pos.mpr hp.1.2
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem weighted_K {F : ℝ → Scalar} (hh : Continuous h) (hf : Joint s t F)
    (hb : ∃ k : ℝ → ℝ, IntegrableOn k (Ioo s t) ∧
      ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ x, |F r x| ≤ k r) :
    Integrable (Function.uncurry (fun r x => K h t r x * F r x))
      ((volume.restrict (Ioo s t)).prod volume) := by
  obtain ⟨k, hk, hbk⟩ := hb
  refine weighted_int (F := fun r x => K h t r x * F r x)
    (τ := fun r => t-r) (d := fun r => (displacement h t r, 0))
    (AEStronglyMeasurable.mul (joint_K hh s t) hf) hk (fun _ hr => sub_pos.mpr hr.2) ?_
  filter_upwards [hbk, ae_restrict_mem measurableSet_Ioo] with r hr ht x
  have hp := heatDensity_nonneg (sub_pos.mpr ht.2) (x - (displacement h t r, 0))
  rw [K_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, mul_comm]
  exact mul_le_mul_of_nonneg_right (hr x) hp

theorem Data.int_force (D : Data s t h M R) :
    Integrable (Function.uncurry (fun r x => K h t r x * R r x))
      ((volume.restrict (Ioo s t)).prod volume) :=
  weighted_K D.cont_h D.joint_R D.force

private theorem Data.int_rate (D : Data s t h M R) (hut : u < t) :
    Integrable (Function.uncurry (fun r x => K' h t r x * M r x))
      ((volume.restrict (Ioo s u)).prod volume) := by
  have hsub : Ioo s u ×ˢ (univ : Set Plane) ⊆ Icc s t ×ˢ univ :=
    fun _ hp => ⟨⟨hp.1.1.le, (hp.1.2.trans hut).le⟩, hp.2⟩
  have hK : Joint s u (K' h t) := Joint.of_cont ((cont_K' D.cont_h t).mono
    (fun _ hp => ⟨hp.1.2.trans hut, hp.2⟩))
  have hM : Joint s u M := Joint.of_cont (D.cont.mono hsub)
  obtain ⟨C, hC⟩ := D.bound
  let k := fun r => 3 * coeff (t-r) * C
  have hc : ContinuousOn k (Icc s u) := by
    unfold k coeff
    intro r hr
    have ht := sub_pos.mpr (hr.2.trans_lt hut)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hi : IntegrableOn k (Ioo s u) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine weighted_int (F := fun r x => K' h t r x * M r x)
    (τ := fun r => 2*(t-r)) (d := fun r => (displacement h t r, 0))
    (AEStronglyMeasurable.mul hK hM) hi
    (fun _ hr => mul_pos two_pos (sub_pos.mpr (hr.2.trans hut))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr x
  have hrt := hr.2.trans hut
  have ha := K'_bound h (D.bound_h r) hrt x
  have hb := (hC r ⟨hr.1.le, hrt.le⟩ x).1
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)).trans_eq ?_
  unfold k wide
  ring

private theorem trunc {f : ℝ × Plane → ℝ}
    (hi : Integrable f ((volume.restrict (Ioo s t)).prod volume)) (hut : u ≤ t) :
    Integrable f ((volume.restrict (Ioo s u)).prod volume) :=
  hi.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Ioo_subset_Ioo_right hut) le_rfl) le_rfl)

theorem Data.before (D : Data s t h M R) (hsu : s ≤ u) (hut : u < t) :
    (∫ x, K h t u x * M u x) = (∫ x, K h t s x * M s x) +
      ∫ r in Ioo s u, ∫ x, K h t r x * R r x := by
  have hi : Integrable (Function.uncurry (fun r x =>
      K' h t r x * M r x + K h t r x * rhs h M R r x))
      ((volume.restrict (Ioo s u)).prod volume) :=
    (D.int_rate hut).add (trunc (weighted_K D.cont_h D.joint_rhs D.rhs_bound) hut.le)
  rw [add_comm, ← sub_eq_iff_eq_add,
    ← integral_sub (D.int_K_M hsu hut) (D.int_K_M le_rfl D.lt)]
  have he : (fun x => ∫ r in Ioo s u, K' h t r x * M r x + K h t r x * rhs h M R r x)
      =ᵐ[volume] (fun x => K h t u x * M u x - K h t s x * M s x) := D.time hsu hut
  refine (integral_congr_ae he.symm).trans ?_
  rw [← integral_integral_swap hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (trunc D.int_force hut.le).prod_right_ae] with r hr hR
  exact D.space hr.1.le (hr.2.trans hut) hR

end Finn.HeatPair
