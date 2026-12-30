-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakTriangle
public import Finn.WindowVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.DuhamelForward

/-! Scalar variation of constants on an open time triangle. The prescribed
initial value is a right trace and need not be the chosen value at time s. -/

structure Primitive (s c : ℝ) (x y : ℝ → ℝ) : Prop where
  integrable : ∀ b > s, IntegrableOn y (Ioo s b)
  eqn : ∀ b > s, x b = c + ∫ t in Ioo s b, y t

namespace Primitive

variable {s c t : ℝ} {x y : ℝ → ℝ}

theorem of_deriv (hx : ∀ t > s, HasDerivAt x (y t) t)
    (h0 : Tendsto x (𝓝[>] s) (𝓝 c)) (hy : ∀ t > s, ContinuousAt y t)
    {l : ℝ} (hl : Tendsto y (𝓝[>] s) (𝓝 l)) : Primitive s c x y := by
  have hi (b : ℝ) (hb : s < b) : IntegrableOn y (Ioo s b) := by
    have hc : ContinuousOn (Function.update y s l) (Icc s b) := by
      rw [continuousOn_update_iff, Icc_sdiff_left]
      exact ⟨fun u hu => (hy u hu.1).continuousWithinAt,
        fun _ => hl.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun u hu => Function.update_of_ne hu.1.ne' _ _) measurableSet_Ioo
  refine ⟨hi, fun b hb => ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb
    (fun t ht => hx t ht.1) ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr
      (hi b hb)) h0 ((hx b hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo] at he
  rw [he, add_sub_cancel]

theorem trace (H : Primitive s c x y) : Tendsto x (𝓝[>] s) (𝓝 c) := by
  have hs : s < s+1 := lt_add_one _
  have hi : IntegrableOn y (Icc s (s+1)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact H.integrable _ hs
  have hc := intervalIntegral.continuousOn_primitive hi s ⟨le_rfl,hs.le⟩
  have h : Tendsto (fun t => ∫ u in Ioc s t, y u) (𝓝[>] s) (𝓝 0) := by
    simpa [ContinuousWithinAt] using hc.mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT hs) Ioo_subset_Icc_self)
  simpa using (tendsto_const_nhds (x := c) |>.add h).congr' (f₂ := x) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [integral_Ioc_eq_integral_Ioo, H.eqn t ht])

theorem continuousAt (H : Primitive s c x y) (ht : s < t) : ContinuousAt x t := by
  have hb := lt_add_one t
  have hi : IntegrableOn y (Icc s (t+1)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact H.integrable _ (ht.trans hb)
  have hc := (intervalIntegral.continuousOn_primitive hi).continuousAt (Icc_mem_nhds ht hb)
  refine (hc.const_add c).congr ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [integral_Ioc_eq_integral_Ioo, H.eqn u hu]

theorem deriv (H : Primitive s c x y) (ht : s < t) (hy : ContinuousAt y t) :
    HasDerivAt x (y t) t := by
  have hb := lt_add_one t
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr (H.integrable _ ht))
    ⟨Ioo s (t+1), Ioo_mem_nhds ht hb, (H.integrable _ (ht.trans hb)).aestronglyMeasurable⟩ hy
  refine (hd.const_add c).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [intervalIntegral.integral_of_le (le_of_lt hu), integral_Ioc_eq_integral_Ioo, H.eqn u hu]

end Primitive

private theorem row_estimate {G : ℝ → ℝ → ℝ} {M : ℝ≥0∞} {b t : ℝ}
    (hM : M < ⊤) (ht : t ∈ Ioo 0 b)
    (h : ∀ r ∈ Ioo 0 t, ‖G t r‖ₑ ≤ ENNReal.ofReal ((t-r) ^ (-(1/2:ℝ))) * M) :
    (∫⁻ r in Ioo 0 t, ‖G t r‖ₑ) ≤
      (∫⁻ r in Ioo 0 b, ENNReal.ofReal (r ^ (-(1/2:ℝ)))) * M := by
  have he := (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage
    (measurableSet_Ioo (a := 0) (b := t))
    (f := fun r => ENNReal.ofReal (r ^ (-(1/2:ℝ)))) (by fun_prop)
  have hs : (fun r => t-r) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext r
    simp only [mem_preimage, mem_Ioo, sub_pos, sub_lt_self_iff, and_comm]
  rw [hs] at he
  refine le_trans ?_ (mul_le_mul_left
    (lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le)) M)
  rw [← he, ← lintegral_mul_const' _ _ hM.ne]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using h r hr

/-- Integrate the variation of constants formula. The initial value of
each column contributes d, and its derivative reproduces the integral
term of the formula for the Laplacian test. -/
theorem variation {x y z p d : ℝ → ℝ} {c : ℝ} {F G : ℝ → ℝ → ℝ}
    (hz : Primitive 0 c z p)
    (hx : ∀ t > 0, IntegrableOn (F t) (Ioo 0 t) ∧ x t = z t + ∫ r in Ioo 0 t, F t r)
    (hy : ∀ t > 0, IntegrableOn (G t) (Ioo 0 t) ∧ y t = p t + ∫ r in Ioo 0 t, G t r)
    (hd : ∀ t > 0, IntegrableOn d (Ioo 0 t))
    (hf : ∀ r > 0, Primitive r (d r) (fun t => F t r) (fun t => G t r))
    (hc : ∀ r > 0, ∀ t > r, ContinuousAt (fun u => G u r) t)
    (hm : ∀ b > 0, ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Ioo 0 b, ∀ r ∈ Ioo 0 t,
      ‖G t r‖ₑ ≤ ENNReal.ofReal ((t-r) ^ (-(1/2:ℝ))) * M) :
    Primitive 0 c x (fun t => y t + d t) := by
  have aux (b : ℝ) (hb : 0 < b) : IntegrableOn y (Ioo 0 b) ∧
      x b = c + ∫ t in Ioo 0 b, y t + d t := by
    obtain ⟨M,hM,hm'⟩ := hm b hb
    have hi : (∫⁻ r in Ioo 0 b, ENNReal.ofReal (r ^ (-(1/2:ℝ)))) < ⊤ := by
      rw [Window.lintegral_power hb (by norm_num)]
      exact ENNReal.ofReal_lt_top
    obtain ⟨hiG,heG⟩ := MildWeak.triangle (μ := volume) (f := G)
      (ENNReal.mul_lt_top hi hM) (fun t ht => (hy t ht.1).1)
      (fun t ht => row_estimate hM ht (hm' t ht)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact fun t ht => (hc r hr.1 t ht.1).continuousWithinAt)
    have ey : ∀ᵐ t ∂volume.restrict (Ioo 0 b), y t = p t + ∫ r in Ioo 0 t, G t r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hy t ht.1).2
    have iy : IntegrableOn y (Ioo 0 b) :=
      ((hz.integrable b hb).add hiG).congr (Filter.EventuallyEq.symm ey)
    have he : (∫ t in Ioo 0 b, ∫ r in Ioo 0 t, G t r) =
        ∫ r in Ioo 0 b, F b r - d r := by
      refine heG.trans (setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_)
      rw [(hf r hr.1).eqn b hr.2, add_sub_cancel_left]
    refine ⟨iy, ?_⟩
    rw [(hx b hb).2, hz.eqn b hb, integral_add iy (hd b hb), integral_congr_ae ey,
      integral_add (hz.integrable b hb) hiG, he, integral_sub (hx b hb).1 (hd b hb)]
    ring
  exact ⟨fun t ht => (aux t ht).1.add (hd t ht), fun t ht => (aux t ht).2⟩

end Finn.DuhamelForward
