-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakTest
public import Finn.SmoothingSpace
public import Finn.ExtensionHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! The two signed terms in Momentum are integrable on the whole
cylinder. Only the finite window containing the test uses estimates
on the solution. -/

variable {K Ω : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
  {φ : Flow} {I : Set ℝ} {s b : ℝ}

def stress (Ω : Set Plane) (F : Force) (g : Field) :=
  ∫ y, pair (F y) (grad g y) ∂dx Ω

def terms (P : Trajectory) (φ : Flow) (p : ℝ × Plane) : ℝ :=
  inner ℝ (P.v p.1 p.2) (adj P.h φ p.1 p.2) -
    pair (P.F p.1 p.2) (grad (φ p.1) p.2)

private theorem product_mem {X : Type} [NormedAddCommGroup X] {u : ℝ → Plane → X}
    {p B : ℝ≥0∞} (hp : p ≠ 0) (hf : p ≠ ⊤) (hB : B < ⊤)
    (hm : AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioo s b)).prod (dx Ω)))
    (hb : ∀ᵐ t ∂volume.restrict (Ioo s b), eLpNorm (u t) p (dx Ω) ≤ B) :
    MemLp (Function.uncurry u) p ((volume.restrict (Ioo s b)).prod (dx Ω)) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp hf hm,
    lintegral_prod _ (hm.eNorm.pow_const p.toReal)]
  refine (lintegral_mono_ae (g := fun _ => B ^ p.toReal) ?_).trans_lt ?_
  · filter_upwards [hm.prodMk_left, hb] with t hmt ht
    change AEStronglyMeasurable (u t) (dx Ω) at hmt
    have h := ENNReal.rpow_le_rpow ht (show 0 ≤ p.toReal from ENNReal.toReal_nonneg)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hf hmt, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ (ENNReal.toReal_pos hp hf).ne', ENNReal.rpow_one] at h
    exact h
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hB.ne)
      (measure_lt_top _ _)

private theorem Probe.product (hφ : Probe Ω I φ) (p : ℝ≥0∞) :
    MemLp (Function.uncurry φ) p ((volume.restrict (Ioo s b)).prod (dx Ω)) := by
  rw [dx, Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hφ.cont.memLp_of_hasCompactSupport hφ.compact).restrict _

private theorem product_inner {u v : ℝ × Plane → Vec} {μ : Measure (ℝ × Plane)}
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] (hu : MemLp u p μ) (hv : MemLp v q μ) :
    Integrable (fun x => inner ℝ (u x) (v x)) μ :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

private theorem velocity (hp : P.Solution K T E) (hb : b ∈ P.I)
    (hg : Probe (exterior K P.a) (Ioo s b) φ) :
    Integrable (fun p : ℝ × Plane => inner ℝ (P.v p.1 p.2) (φ p.1 p.2))
      ((volume.restrict (Ioo s b)).prod (dx (exterior K P.a))) := by
  have hs : Ioo s b ⊆ P.I := fun _ ht => Tested.earlier hp.2.2.1 hb ht.2
  have : SFinite (dx (exterior K P.a)) := by unfold dx; infer_instance
  have hm := hp.2.2.2.1.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ hs) le_rfl)
  have := Tested.conjugate
  refine product_inner (product_mem (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by finiteness)
    hp.2.2.2.2.2.2.1 hm ?_) (hg.product (4/3))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact le_biSup (fun u => eLpNorm (P.v u) 4 (dx (exterior K P.a))) (hs ht)

private theorem forcing (hp : P.Solution K T E) (hb : b ∈ P.I)
    (hφ : Smooth (exterior K P.a) (Ioo s b) φ) :
    Integrable (fun p : ℝ × Plane => pair (P.F p.1 p.2) (grad (φ p.1) p.2))
      ((volume.restrict (Ioo s b)).prod (dx (exterior K P.a))) := by
  have hs : Ioo s b ⊆ P.I := fun _ ht => Tested.earlier hp.2.2.1 hb ht.2
  have : SFinite (dx (exterior K P.a)) := by unfold dx; infer_instance
  have hm := hp.2.2.2.2.1.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ hs) le_rfl)
  have hZ := hp.2.2.2.2.2.2.2.1
  have hf : MemLp (Function.uncurry P.F) 3
      ((volume.restrict (Ioo s b)).prod (dx (exterior K P.a))) := by
    refine product_mem (by norm_num) (by finiteness) (B := 4 * P.Z K) (by finiteness) hm ?_
    filter_upwards [Smoothing.stress_ae hp hb s] with t ht
    exact (eLpNorm_mono_real ht.1.aestronglyMeasurable
      (fun y => Extension.norm_le_matrixSize (P.F t y))).trans ht.2
  have : ENNReal.HolderTriple 3 (3/2) 1 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  exact integrable_finsetSum _ fun i _ =>
    product_inner (hf.eval i) ((hφ.space i).probe.product (3/2))

/-- Reduction to the difference of the two iterated integrals, with
integrability on the original unrestricted time axis. -/
theorem reduce (hp : P.Solution K T E) (hb : b ∈ P.I) (hh : Continuous P.h)
    (hφ : Test (exterior K P.a) (Ioo s b) φ) :
    let Ω := exterior K P.a
    Integrable (terms P φ) (volume.prod (dx Ω)) ∧
    IntegrableOn (fun t => pairing Ω (P.v t) (adj P.h φ t)) (Ioo s b) ∧
    IntegrableOn (fun t => stress Ω (P.F t) (φ t)) (Ioo s b) ∧
    (∫ p, terms P φ p ∂volume.prod (dx Ω)) =
      (∫ t in Ioo s b, pairing Ω (P.v t) (adj P.h φ t)) -
      ∫ t in Ioo s b, stress Ω (P.F t) (φ t) := by
  let Ω := exterior K P.a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h := smooth_of_test hφ
  have ha := h.adj hh
  have hv := velocity hp hb ha
  have hf := forcing hp hb h
  have hs : Function.support (terms P φ) ⊆ Ioo s b ×ˢ (univ : Set Plane) := by
    intro p hne
    refine ⟨?_, mem_univ _⟩
    by_contra ht
    apply hne
    have hz (i : Fin 2) : Dx i (φ p.1) = 0 := (h.space i).probe.zero ht
    simp [terms, ha.zero ht, pair, grad, hz]
  have hi : Integrable (terms P φ) ((volume.restrict (Ioo s b)).prod (dx Ω)) := hv.sub hf
  rw [Measure.restrict_prod_eq_prod_univ] at hi
  refine ⟨(integrableOn_iff_integrable_of_support_subset hs).mp hi, hv.integral_prod_left,
    hf.integral_prod_left, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (Function.support_subset_iff'.mp hs),
    ← Measure.restrict_prod_eq_prod_univ]
  unfold terms
  rw [integral_sub hv hf, integral_prod _ hv, integral_prod _ hf]
  rfl

end Finn.MildWeak
