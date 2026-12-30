-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! Recover the density needed in the duality argument from ordinary
energy testing and weak attainability of initial data. The static
experiment below uses no evolution family. -/

variable {K Ω : Set Plane} {a : ℝ} {u g : Field} {D : Force} {φ : Flow}

private def termTime (u : Field) (φ : Flow) (p : ℝ × Plane) :=
  inner ℝ (u p.2) (MildWeak.time φ p.1 p.2)

private def termBody (g : Field) (φ : Flow) (p : ℝ × Plane) :=
  inner ℝ (g p.2) (φ p.1 p.2)

private theorem unrestricted {f : ℝ × Plane → ℝ}
    (hs : Function.support f ⊆ Ioo 0 1 ×ˢ univ) (hi : Integrable f (cylinder Ω 1))
    (he : (∫ p, f p ∂cylinder Ω 1) = 0) :
    Integrable f (volume.prod (dx Ω)) ∧ (∫ p, f p ∂volume.prod (dx Ω)) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  unfold EnergyTest.cylinder at hi he
  rw [Measure.restrict_prod_eq_prod_univ] at hi he
  exact ⟨(integrableOn_iff_integrable_of_support_subset hs).mp hi,
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp hs)).symm.trans he⟩

private theorem time_zero (hu : MemLp u 2 (dx Ω)) (hφ : Test Ω (Ioo 0 1) φ) :
    Integrable (termTime u φ) (volume.prod (dx Ω)) ∧
    (∫ p, termTime u φ p ∂volume.prod (dx Ω)) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h := MildWeak.smooth_of_test hφ
  have hi : Integrable (termTime u φ) (cylinder Ω 1) :=
    inner_integrable (hu.comp_snd _) (test_mem h.time)
  refine unrestricted ?_ hi ?_
  · rintro ⟨s,y⟩ hp
    refine ⟨?_, mem_univ _⟩
    by_contra hn
    apply hp
    simp only [termTime, h.time.probe.zero hn, Pi.zero_apply, inner_zero_right]
  · rw [integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have hd : ContDiff ℝ 1 (fun s => φ s y) :=
      (h.smooth.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hc : ContDiff ℝ 1 (fun s => inner ℝ (u y) (φ s y)) :=
      (innerSL ℝ (u y)).contDiff.comp hd
    have hac : AbsolutelyContinuousOnInterval (fun s => inner ℝ (u y) (φ s y)) 0 1 :=
      hc.contDiffOn.absolutelyContinuousOnInterval
    have he := hac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      h.probe.zero (t := 1) (by simp), h.probe.zero (t := 0) (by simp)] at he
    simp only [Pi.zero_apply, inner_zero_right, sub_zero] at he
    refine (integral_congr_ae ?_).trans he
    apply ae_of_all
    intro s
    simpa only [termTime, MildWeak.time, inner_zero_left, add_zero] using
      ((hasDerivAt_const s (u y)).inner ℝ (hd.differentiable one_ne_zero s).hasDerivAt).deriv.symm

private theorem body_zero (hg : MemLp g 2 (dx Ω))
    (he : ∀ q, Probe Ω q → pairing Ω q g = 0) (hφ : Test Ω (Ioo 0 1) φ) :
    Integrable (termBody g φ) (volume.prod (dx Ω)) ∧
    (∫ p, termBody g φ p ∂volume.prod (dx Ω)) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h := MildWeak.smooth_of_test hφ
  have hi : Integrable (termBody g φ) (cylinder Ω 1) :=
    inner_integrable (hg.comp_snd _) (test_mem h)
  refine unrestricted ?_ hi ?_
  · rintro ⟨s,y⟩ hp
    refine ⟨?_, mem_univ _⟩
    by_contra hn
    apply hp
    simp only [termBody, h.probe.zero hn, Pi.zero_apply, inner_zero_right]
  · rw [integral_prod _ hi]
    exact integral_eq_zero_of_ae (ae_of_all _ fun s =>
      (pairing_comm Ω g (φ s)).trans (he _ ⟨h.probe.slice s,hφ.2.2.2 s⟩))

private theorem constant_admissible (hu : ZeroTrace Ω u D) (hs : Solenoidal Ω u) :
    Admissible Ω 1 (fun _ => u) (fun _ => D) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact ⟨hu.1.aestronglyMeasurable.comp_snd,
    (iSup₂_le fun _ _ => le_rfl).trans_lt hu.1.eLpNorm_lt_top, hu.2.1.comp_snd _,
    ae_of_all _ fun _ => hu, fun _ _ => hs, fun _ _ => continuousOn_const⟩

private theorem constant_forced (hu : ZeroTrace Ω u D) (hs : Solenoidal Ω u)
    (hg : MemLp g 2 (dx Ω)) (he : ∀ q, Probe Ω q → pairing Ω q g = 0) :
    Forced Ω 1 0 (fun _ => u) (fun _ => g) (fun _ => -D) := by
  intro φ hφ
  obtain ⟨it,et⟩ := time_zero hu.1 hφ
  obtain ⟨ib,eb⟩ := body_zero hg he hφ
  obtain ⟨i0,e0⟩ := term_zero (constant_admissible hu hs) hφ 0
  obtain ⟨i1,e1⟩ := term_zero (constant_admissible hu hs) hφ 1
  have hspl : density 0 (fun _ => u) (fun _ => g) (fun _ => -D) φ =
      (termTime u φ + termBody g φ) +
      (term (fun _ => u) (fun _ => D) φ 0 + term (fun _ => u) (fun _ => D) φ 1) := by
    funext p
    simp only [density, termTime, termBody, term, MildWeak.space, MildWeak.time,
      Pi.add_apply, Pi.zero_apply, Pi.neg_apply, zero_smul, add_zero, lap, grad, pair,
      Fin.sum_univ_two, inner_add_right, inner_neg_left]
    ring
  rw [hspl]
  refine ⟨(it.add ib).add (i0.add i1), ?_⟩
  rw [integral_add' (it.add ib) (i0.add i1), integral_add' it ib, integral_add' i0 i1,
    et, eb, e0, e1, add_zero, add_zero]

/-- A load invisible to compact solenoidal tests is orthogonal to every
solenoidal H¹₀ field. Indeed the stationary field with stress −∇u still
solves the forced equation after adding this load, so its work vanishes. -/
theorem stationary (ht : Testing K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hu : ZeroTrace (exterior K a) u D) (hs : Solenoidal (exterior K a) u)
    (hg : MemLp g 2 (dx (exterior K a)))
    (he : ∀ q, Probe (exterior K a) q → pairing (exterior K a) q g = 0) :
    pairing (exterior K a) u g = 0 := by
  let Ω := exterior K a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h := ht a ha 1 one_pos 0 measurable_const (by simp)
    (fun _ => u) (fun _ => g) (fun _ => -D) (fun _ => D)
    (constant_admissible hu hs) (hg.comp_snd _) (hu.2.1.neg.comp_snd _)
    (constant_forced hu hs hg he) 1 (right_mem_Icc.mpr zero_le_one)
  have hw (y : Plane) : rate (u y) (g y) (-D y) (D y) = 2 * inner ℝ (u y) (g y) := by
    rw [rate, matrixSize, Real.sq_sqrt (by positivity), real_inner_comm (g y) (u y)]
    simp only [pair, Pi.neg_apply, inner_neg_left, real_inner_self_eq_norm_sq,
      Finset.sum_neg_distrib]
    ring
  have hz := h.2
  rw [integral_prod _ h.1] at hz
  simp only [Pi.neg_apply, hw, integral_const_mul, setIntegral_const, Real.volume_real_Ioo,
    sub_zero, max_eq_left zero_le_one, one_smul] at hz
  have hkin : kinetic (exterior K a) (fun _ => u) 1 = kinetic (exterior K a) (fun _ => u) 0 := rfl
  rw [hkin] at hz
  unfold pairing
  linarith only [hz]

end Finn.DualMild
