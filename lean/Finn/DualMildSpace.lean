-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildBalance
public import Finn.MildWeakTest
public import Finn.DirichletParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

open MildWeak

/-! Pass the spatial integration by parts formula from compact smooth
fields to the graph closure defining the zero trace. -/

variable {Ω : Set Plane} {u v : Field} {D : Force} {k : ℝ} {z φ : Flow} {G : Stress}

theorem pairing_limit {f : ℕ → Field} (hf : ∀ n, MemLp (f n) 2 (dx Ω))
    (hu : MemLp u 2 (dx Ω)) (hv : MemLp v 2 (dx Ω))
    (ht : Tendsto (fun n => eLpNorm (f n - u) 2 (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => pairing Ω (f n) v) atTop (𝓝 (pairing Ω u v)) := by
  have he (w : Field) (hw : MemLp w 2 (dx Ω)) :
      pairing Ω w v = inner ℝ (hw.toLp w) (hv.toLp v) := by
    rw [pairing, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hv.coeFn_toLp] with y hy hv'
    rw [hy,hv']
  simp_rw [fun n => he (f n) (hf n), he u hu]
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf u hu).mpr ht).inner
    (𝕜 := ℝ) tendsto_const_nhds

theorem smooth_mem (hu : SmoothTest Ω u) : MemLp u 2 (dx Ω) :=
  (hu.1.continuous.memLp_of_hasCompactSupport (μ := volume) hu.2.1).restrict _

private theorem parts_smooth (hu : SmoothTest Ω u) (hv : SmoothTest Ω v) (i : Fin 2) :
    pairing Ω (Dx i u) v = -pairing Ω u (Dx i v) := by
  have he {g : Field} (hg : SmoothTest Ω g) (f : Field) :
      pairing Ω f g = ∫ x, inner ℝ (f x) (g x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport g from
      fun hm => hy (hg.2.2 hm)), inner_zero_right]
  rw [he hv, he (Tested.smooth_Dx hv i)]
  exact Dirichlet.parts_dot hu.1 ⟨hv.1, hv.2.1, subset_univ _⟩ i

theorem parts (hu : ZeroTrace Ω u D) (hv : SmoothTest Ω v) (i : Fin 2) :
    pairing Ω (fun y => D y i) v = -pairing Ω u (Dx i v) := by
  obtain ⟨hm, hd, f, hf, ht, hD⟩ := hu
  have hi : Tendsto (fun n => eLpNorm (Dx i (f n) - fun y => D y i) 2 (dx Ω)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze hD (fun _ => bot_le) fun n => ?_
    exact eLpNorm_mono ((smooth_mem (Tested.smooth_Dx (hf n) i)).sub
      (hd.eval i)).aestronglyMeasurable (fun y => norm_le_pi_norm ((grad (f n)-D) y) i)
  have h1 := pairing_limit (fun n => smooth_mem (Tested.smooth_Dx (hf n) i))
    (hd.eval i) (smooth_mem hv) hi
  have h2 := (pairing_limit (fun n => smooth_mem (hf n)) hm
    (smooth_mem (Tested.smooth_Dx hv i)) ht).neg
  exact tendsto_nhds_unique h1 (h2.congr fun n => (parts_smooth (hf n) hv i).symm)

theorem admissible_mem (hz : Admissible Ω k z G) :
    MemLp (Function.uncurry z) 2 (cylinder Ω k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero (by finiteness) hz.meas,
    lintegral_prod _ (hz.meas.eNorm.pow_const _), ENNReal.toReal_ofNat]
  refine lt_of_le_of_lt (b := ∫⁻ _ in Ioo (0:ℝ) k, ⨆ s ∈ Icc 0 k, kinetic Ω z s)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' := Ioo_subset_Icc_self hs
    simp_rw [ENNReal.rpow_two]
    exact (kinetic_eq (hz.mem hs')).symm.le.trans (le_biSup (kinetic Ω z) hs')
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hz.sup_lt (by rw [Real.volume_Ioo]; finiteness)

theorem test_mem (hφ : Smooth Ω (Ioo 0 k) φ) :
    MemLp (Function.uncurry φ) 2 (cylinder Ω k) := by
  unfold EnergyTest.cylinder dx
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact).restrict _

def term (z : Flow) (G : Stress) (φ : Flow) (i : Fin 2) (p : ℝ × Plane) : ℝ :=
  inner ℝ (z p.1 p.2) (space i (space i φ) p.1 p.2) +
    inner ℝ (G p.1 p.2 i) (space i φ p.1 p.2)

theorem term_zero (hz : Admissible Ω k z G) (hφ : Test Ω (Ioo 0 k) φ) (i : Fin 2) :
    Integrable (term z G φ i) (volume.prod (dx Ω)) ∧
    (∫ p, term z G φ i p ∂volume.prod (dx Ω)) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h1 := (smooth_of_test hφ).space i
  have h2 := h1.space i
  have hi : Integrable (term z G φ i) (cylinder Ω k) :=
    (inner_integrable (admissible_mem hz) (test_mem h2)).add
      (inner_integrable (hz.grad.eval i) (test_mem h1))
  have he : (∫ p, term z G φ i p ∂cylinder Ω k) = 0 := by
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz.trace] with s hs
    unfold term
    rw [integral_add (inner_integrable hs.1 (h2.probe.mem 2 s))
      (inner_integrable (hs.2.1.eval i) (h1.probe.mem 2 s))]
    exact add_eq_zero_iff_neg_eq.mpr (parts hs (h1.probe.slice s) i).symm
  have hs : Function.support (term z G φ i) ⊆ Ioo 0 k ×ˢ univ := by
    rintro ⟨s,y⟩ hp
    refine ⟨?_, mem_univ _⟩
    by_contra hn
    apply hp
    simp only [term, h1.probe.zero hn, h2.probe.zero hn, Pi.zero_apply, inner_zero_right, add_zero]
  unfold EnergyTest.cylinder at hi he
  rw [Measure.restrict_prod_eq_prod_univ] at hi he
  exact ⟨(integrableOn_iff_integrable_of_support_subset hs).mp hi,
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp hs)).symm.trans he⟩

end Finn.DualMild
