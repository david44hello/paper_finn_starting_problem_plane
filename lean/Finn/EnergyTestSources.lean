-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

open Capacity

variable {Ω : Set Plane} {r a : ℝ} {u e : Flow} {P : Cut} {d : Speed}

/-- Regularity on the closed time window. The clamped representative
allows difference quotients on all of space-time. -/
def clampFlow (r : ℝ) (e : Flow) : Flow := fun s => e (max 0 (min s r))

theorem clamp_eq (e : Flow) {s : ℝ} (hs : s ∈ Icc 0 r) : clampFlow r e s = e s := by
  rw [clampFlow, min_eq_left hs.2, max_eq_right hs.1]

theorem clamp_meas (hr : 0 < r) (hP : P.Valid a r u) :
    Measurable (Function.uncurry (clampFlow r (P.error u))) := by
  have hi : MapsTo (fun s => max (0 : ℝ) (min s r)) univ (Icc 0 r) :=
    fun _ _ => ⟨le_max_left .., max_le hr.le (min_le_right ..)⟩
  apply measurable_uncurry_of_continuous_of_measurable
  · intro y
    obtain ⟨_, hl⟩ := hP.time y
    exact continuousOn_univ.mp (hl.continuousOn.comp
      ((continuous_const.max (continuous_id.min continuous_const)).continuousOn) hi)
  · exact fun s => (hP.smooth_error (hi (mem_univ s))).continuous.measurable

theorem lift_ae {p : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Ioo 0 r), p t) :
    ∀ᵐ x ∂cylinder Ω r, p x.1 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem error_meas (hr : 0 < r) (hP : P.Valid a r u) :
    AEStronglyMeasurable (Function.uncurry (P.error u)) (cylinder Ω r) := by
  apply (clamp_meas hr hP).aestronglyMeasurable.congr
  filter_upwards [lift_ae (r := r) (Ω := Ω) (ae_restrict_mem measurableSet_Ioo)] with p hp
  exact congrFun (clamp_eq _ (Ioo_subset_Icc_self hp)) _

theorem error_time_meas (hr : 0 < r) (hP : P.Valid a r u) :
    AEStronglyMeasurable (Function.uncurry (timeSource (P.error u))) (cylinder Ω r) := by
  let f := Function.uncurry (clampFlow r (P.error u))
  have hf : Measurable f := clamp_meas hr hP
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
    (f := fun z p => z⁻¹ • (f (p.1 + z, p.2) - f p))
  · intro z
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [lift_ae (Ω := Ω) (r := r) (ae_restrict_mem measurableSet_Ioo),
      lift_ae (Ω := Ω) hP.deriv] with p hp hd
    have he : (fun s => P.error u s p.2) =ᶠ[𝓝 p.1] fun s => f (s, p.2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with s hs
      exact congrFun (clamp_eq _ (Ioo_subset_Icc_self hs)).symm _
    exact ((hd p.2).hasDerivAt.congr_of_eventuallyEq he.symm).tendsto_slope_zero_right

theorem error_space_meas (hr : 0 < r) (hP : P.Valid a r u) (i : Fin 2) :
    AEStronglyMeasurable (Function.uncurry (fun s => Dx i (P.error u s))) (cylinder Ω r) := by
  let f := Function.uncurry (clampFlow r (P.error u))
  have hf : Measurable f := clamp_meas hr hP
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
    (f := fun z p => z⁻¹ • (f (p.1, p.2 + z • axis i) - f p))
  · intro z
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [lift_ae (Ω := Ω) (r := r) (ae_restrict_mem measurableSet_Ioo)] with p hp
    have h := Ioo_subset_Icc_self hp
    simp only [f, Function.uncurry, clamp_eq _ h]
    exact (((hP.smooth_error h).differentiable (by simp) p.2).hasFDerivAt.hasLineDerivAt
      (axis i)).tendsto_slope_zero_right

/-- Recover an L² source from an iterated nonnegative integral, with the
measurability proof kept separate. -/
theorem mem_of_cost {v : Flow} (hv : AEStronglyMeasurable (Function.uncurry v) (cylinder Ω r))
    (hc : (∫⁻ s in Ioo 0 r, ∫⁻ y, cost d e s y ∂dx Ω) < ⊤)
    (h : ∀ s y, ‖v s y‖ₑ ^ 2 ≤ cost d e s y) :
    MemLp (Function.uncurry v) 2 (cylinder Ω r) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by finiteness) hv,
    ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  rw [lintegral_prod _ (hv.eNorm.pow_const (2 : ℕ))]
  exact lt_of_le_of_lt (lintegral_mono fun s => lintegral_mono (h s)) hc

/-- Finite cost suffices to integrate the source and its gradient, even for
cutoffs without a quantitative derivative bound. -/
theorem error_sources (hr : 0 < r) (hP : P.Valid a r u)
    (hd : Measurable d)
    (hc : (∫⁻ s in Ioo 0 r, ∫⁻ y, cost d (P.error u) s y ∂dx Ω) < ⊤) :
    MemLp (Function.uncurry (timeSource (P.error u))) 2 (cylinder Ω r) ∧
    (∀ i, MemLp (Function.uncurry (fun s => Dx i (P.error u s))) 2 (cylinder Ω r)) ∧
    MemLp (Function.uncurry (flux d (P.error u))) 2 (cylinder Ω r) := by
  have hgrad (i : Fin 2) :
      MemLp (Function.uncurry (fun s => Dx i (P.error u s))) 2 (cylinder Ω r) := by
    apply mem_of_cost (error_space_meas hr hP i) hc
    intro s y
    fin_cases i
    · exact ((le_add_self).trans (le_add_right le_rfl)).trans (le_add_right le_rfl)
    · exact le_add_self.trans (le_add_right le_rfl)
  refine ⟨mem_of_cost (error_time_meas hr hP) hc (fun _ _ =>
    ((le_add_right le_rfl).trans (le_add_right le_rfl)).trans (le_add_right le_rfl)), hgrad, ?_⟩
  have hm : MemLp (Function.uncurry (fun s y => d s • P.error u s y)) 2 (cylinder Ω r) :=
    mem_of_cost ((hd.comp measurable_fst).aestronglyMeasurable.smul (error_meas hr hP))
      hc (fun _ _ => le_add_self)
  apply memLp_pi_iff.mpr
  intro i
  fin_cases i
  · exact hm.sub (hgrad 0)
  · exact (hgrad 1).neg

end Finn.EnergyTest
