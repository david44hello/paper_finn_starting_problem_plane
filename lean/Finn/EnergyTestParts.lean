-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestEquation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

/-! Integration by parts for the correction. There is no boundary
condition on this field. The test vanishes near the boundary. -/

variable {Ω : Set Plane} {r : ℝ} {φ e : Flow}

private structure CompactTest (Ω : Set Plane) (r : ℝ) (φ : Flow) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry φ)
  compact : HasCompactSupport (Function.uncurry φ)
  supp : tsupport (Function.uncurry φ) ⊆ Ioo 0 r ×ˢ Ω

private theorem CompactTest.zero (h : CompactTest Ω r φ) {s : ℝ} (hs : s ∉ Ioo 0 r)
    (y : Plane) : φ s y = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (show (s, y) ∉ tsupport (Function.uncurry φ) from
    fun h' => hs (h.supp h').1) |>.eq_of_nhds

private theorem CompactTest.slice (h : CompactTest Ω r φ) (s : ℝ) :
    SmoothTest Ω (φ s) := by
  have hs : tsupport (φ s) ⊆ (fun y => (s,y)) ⁻¹' tsupport (Function.uncurry φ) := by
    refine closure_minimal (fun y hy => subset_tsupport (Function.uncurry φ)
      (show (s,y) ∈ Function.support (Function.uncurry φ) from hy)) ?_
    exact (isClosed_tsupport _).preimage (continuous_const.prodMk continuous_id)
  refine ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id), ?_,
    fun y hy => (h.supp (hs hy)).2⟩
  exact (h.compact.isCompact.image continuous_snd).of_isClosed_subset
    (isClosed_tsupport _) (fun y hy => ⟨(s,y), hs hy, rfl⟩)

private theorem CompactTest.mem (h : CompactTest Ω r φ) :
    MemLp (Function.uncurry φ) 2 (cylinder Ω r) := by
  unfold cylinder dx
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (h.smooth.continuous.memLp_of_hasCompactSupport h.compact).restrict _

private theorem CompactTest.derivative (h : CompactTest Ω r φ) (v : ℝ × Plane) (ψ : Flow)
    (hψ : ∀ p : ℝ × Plane, ψ p.1 p.2 = fderiv ℝ (Function.uncurry φ) p v) :
    CompactTest Ω r ψ := by
  have he : Function.uncurry ψ = fun p => fderiv ℝ (Function.uncurry φ) p v := funext hψ
  constructor <;> rw [he]
  · exact (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · exact h.compact.fderiv_apply ℝ v
  · exact (tsupport_fderiv_apply_subset ℝ v).trans h.supp

private def column (i : Fin 2) (φ : Flow) : Flow := fun s => Dx i (φ s)

private theorem CompactTest.space (h : CompactTest Ω r φ) (i : Fin 2) :
    CompactTest Ω r (column i φ) := by
  apply h.derivative (0, axis i)
  rintro ⟨s, y⟩
  have hd := (h.smooth.differentiable (by simp) (s,y)).hasFDerivAt
  have hb := hd.comp y ((hasFDerivAt_const (𝕜 := ℝ) s y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  exact congrArg (fun L : Plane →L[ℝ] Vec => L (axis i)) hb.fderiv

private theorem CompactTest.time (h : CompactTest Ω r φ) :
    CompactTest Ω r (timeSource φ) := by
  apply h.derivative (1, 0)
  rintro ⟨s, y⟩
  have hd := (h.smooth.differentiable (by simp) (s,y)).hasFDerivAt
  have hb := hd.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
  exact hb.deriv

private theorem space_parts {f g : Field} (hf : ContDiff ℝ ∞ f) (hg : SmoothTest Ω g)
    (i : Fin 2) :
    (∫ y, inner ℝ (f y) (Dx i g y) + inner ℝ (Dx i f y) (g y) ∂dx Ω) = 0 := by
  have hdc {w : Field} (hw : ContDiff ℝ ∞ w) : Continuous (Dx i w) :=
    ((hw.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := axis i))).continuous
  have hi : Integrable (fun y => inner ℝ (f y) (Dx i g y)) :=
    (hf.continuous.inner (hdc hg.1)).integrable_of_hasCompactSupport
      ((hg.2.1.fderiv_apply ℝ (axis i)).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun y hy => subset_tsupport (Dx i g) (show Dx i g y ≠ 0 from
          fun h => hy (by simp [h]))) (isClosed_tsupport _)))
  have hi' (w : Field) (hw : Continuous w) : Integrable (fun y => inner ℝ (w y) (g y)) :=
    (hw.inner hg.1.continuous).integrable_of_hasCompactSupport
      (hg.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
        (fun y hy => subset_tsupport g (show g y ≠ 0 from
          fun h => hy (by simp [h]))) (isClosed_tsupport _)))
  have hp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := f) (g := g) (v := axis i)
    (hi' _ (hdc hf)) hi (hi' _ hf.continuous)
    (fun y _ => hf.differentiable (by simp) y)
    (fun y _ => hg.1.differentiable (by simp) y)
  unfold dx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_add hi (hi' _ (hdc hf))]
  · exact add_eq_zero_iff_eq_neg.mpr hp
  · intro y hy
    have hs : y ∉ tsupport g := fun he => hy (hg.2.2 he)
    simp [Dx, fderiv_of_notMem_tsupport ℝ hs, image_eq_zero_of_notMem_tsupport hs]

private theorem ac_inner {f g : ℝ → Vec} (hf : AbsolutelyContinuousOnInterval f 0 r)
    (hg : AbsolutelyContinuousOnInterval g 0 r) :
    AbsolutelyContinuousOnInterval (fun t => inner ℝ (f t) (g t)) 0 r := by
  have hm (i : Fin 2) : AbsolutelyContinuousOnInterval (fun t => g t i * f t i) 0 r := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith
    exact (h.comp_absolutelyContinuousOnInterval hg).fun_mul
      (h.comp_absolutelyContinuousOnInterval hf)
  simpa [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply] using (hm 0).fun_add (hm 1)

private theorem time_parts (hr : 0 < r) (hφ : CompactTest Ω r φ)
    (hl : ∀ y, ∃ L, LipschitzOnWith L (fun s => e s y) (Icc 0 r))
    (hd : ∀ᵐ s ∂volume.restrict (Ioo 0 r), ∀ y, DifferentiableAt ℝ (fun t => e t y) s)
    (y : Plane) :
    (∫ s in Ioo 0 r, inner ℝ (e s y) (timeSource φ s y) +
      inner ℝ (timeSource e s y) (φ s y)) = 0 := by
  obtain ⟨L, hl⟩ := hl y
  rw [← uIcc_of_le hr.le] at hl
  have ht : ContDiff ℝ 1 (fun t => φ t y) :=
    (hφ.smooth.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hac := ac_inner hl.absolutelyContinuousOnInterval ht.contDiffOn.absolutelyContinuousOnInterval
  have h := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
    hφ.zero (s := r) (by simp) y, hφ.zero (s := 0) (by simp) y,
    inner_zero_right, inner_zero_right, sub_zero] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hd] with s hs
  exact ((hs y).hasDerivAt.inner ℝ (ht.differentiable one_ne_zero s).hasDerivAt).deriv.symm

private def timeTerm (e φ : Flow) (p : ℝ × Plane) : ℝ :=
  inner ℝ (e p.1 p.2) (timeSource φ p.1 p.2) +
    inner ℝ (timeSource e p.1 p.2) (φ p.1 p.2)

private def spaceTerm (e φ : Flow) (i : Fin 2) (p : ℝ × Plane) : ℝ :=
  inner ℝ (e p.1 p.2) (column i (column i φ) p.1 p.2) +
    inner ℝ (column i e p.1 p.2) (column i φ p.1 p.2)

private theorem split (d : Speed) (e φ : Flow) :
    density d e (timeSource e) (flux d e) φ =
      timeTerm e φ + spaceTerm e φ 0 + spaceTerm e φ 1 := by
  funext p
  simp only [density, timeTerm, spaceTerm, Pi.add_apply, column, flux, grad,
    pair, lap, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_add_right, inner_sub_left, inner_neg_left, real_inner_smul_left,
    real_inner_smul_right, timeSource]
  ring

/-- For any drift, differentiating the correction in the distributional
equation contributes exactly its time derivative and the divergence of
the flux. Lipschitz in time at each spatial point suffices for the FTC.
The L² hypotheses justify Fubini without a uniform pointwise time bound. -/
theorem correction_parts (hr : 0 < r)
    (hs : ∀ s ∈ Icc 0 r, ContDiff ℝ ∞ (e s))
    (hl : ∀ y, ∃ L, LipschitzOnWith L (fun s => e s y) (Icc 0 r))
    (hd : ∀ᵐ s ∂volume.restrict (Ioo 0 r), ∀ y, DifferentiableAt ℝ (fun t => e t y) s)
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω r))
    (ht : MemLp (Function.uncurry (timeSource e)) 2 (cylinder Ω r))
    (hg : ∀ i, MemLp (Function.uncurry (fun s => Dx i (e s))) 2 (cylinder Ω r))
    (d : Speed) : Forced Ω r d e (timeSource e) (flux d e) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  intro φ htest
  have h : CompactTest Ω r φ := ⟨htest.1, htest.2.1, htest.2.2.1⟩
  have it : Integrable (timeTerm e φ) (cylinder Ω r) :=
    (inner_integrable he h.time.mem).add (inner_integrable ht h.mem)
  have ix (i : Fin 2) : Integrable (spaceTerm e φ i) (cylinder Ω r) :=
    (inner_integrable he ((h.space i).space i).mem).add
      (inner_integrable (hg i) (h.space i).mem)
  have et : (∫ p, timeTerm e φ p ∂cylinder Ω r) = 0 := by
    rw [integral_prod_symm _ it]
    simp only [timeTerm, time_parts hr h hl hd, integral_zero]
  have ex (i : Fin 2) : (∫ p, spaceTerm e φ i p ∂cylinder Ω r) = 0 := by
    rw [integral_prod _ (ix i)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
    exact space_parts (hs s (Ioo_subset_Icc_self hs')) ((h.space i).slice s) i
  rw [split]
  let f := timeTerm e φ + spaceTerm e φ 0 + spaceTerm e φ 1
  have hsupp : Function.support f ⊆ Ioo 0 r ×ˢ univ := by
    rintro ⟨s,y⟩ hp
    refine ⟨?_, mem_univ _⟩
    by_contra hn
    apply hp
    simp only [f, Pi.add_apply, timeTerm, spaceTerm, h.zero hn, h.time.zero hn,
      (h.space 0).zero hn, (h.space 1).zero hn, ((h.space 0).space 0).zero hn,
      ((h.space 1).space 1).zero hn, inner_zero_right, add_zero]
  have hi : Integrable f (cylinder Ω r) := (it.add (ix 0)).add (ix 1)
  have hh : (∫ p, f p ∂cylinder Ω r) = 0 := by
    unfold f
    rw [integral_add' (it.add (ix 0)) (ix 1),
      integral_add' it (ix 0), et, ex, ex, add_zero, add_zero]
  unfold cylinder at hi hh
  rw [Measure.restrict_prod_eq_prod_univ] at hi hh
  exact ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hi,
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => Classical.byContradiction fun hn => hp (hsupp hn))).symm.trans hh⟩

private def productDeriv (i : Fin 2) (e φ : Flow) (p : ℝ × Plane) :=
  inner ℝ (e p.1 p.2) (column i φ p.1 p.2) +
    inner ℝ (column i e p.1 p.2) (φ p.1 p.2)

private def NullIntegral (μ : Measure (ℝ × Plane)) (f : ℝ × Plane → ℝ) :=
  Integrable f μ ∧ (∫ p, f p ∂μ) = 0

private theorem NullIntegral.add {μ : Measure (ℝ × Plane)} {f g : ℝ × Plane → ℝ}
    (hf : NullIntegral μ f) (hg : NullIntegral μ g) : NullIntegral μ (f + g) :=
  ⟨hf.1.add hg.1, by rw [integral_add' hf.1 hg.1, hf.2, hg.2, add_zero]⟩

private theorem NullIntegral.sub {μ : Measure (ℝ × Plane)} {f g : ℝ × Plane → ℝ}
    (hf : NullIntegral μ f) (hg : NullIntegral μ g) : NullIntegral μ (f - g) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub' hf.1 hg.1, hf.2, hg.2, sub_zero]⟩

private theorem product_zero (i : Fin 2) (hφ : CompactTest Ω r φ)
    (hs : ∀ s ∈ Icc 0 r, ContDiff ℝ ∞ (e s))
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω r))
    (hg : MemLp (Function.uncurry (column i e)) 2 (cylinder Ω r))
    {d : Speed} (hd : Measurable d) (hb : ∀ s, |d s| ≤ 1) :
    NullIntegral (cylinder Ω r) (fun p => d p.1 * productDeriv i e φ p) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hi : Integrable (productDeriv i e φ) (cylinder Ω r) :=
    (inner_integrable he (hφ.space i).mem).add (inner_integrable hg hφ.mem)
  have hd' : Integrable (fun p => d p.1 * productDeriv i e φ p) (cylinder Ω r) := by
    apply hi.norm.mono' ((hd.comp measurable_fst).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    refine ae_of_all _ fun p => ?_
    change ‖d p.1 * productDeriv i e φ p‖ ≤ ‖productDeriv i e φ p‖
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  refine ⟨hd', ?_⟩
  rw [integral_prod _ hd']
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
  rw [integral_const_mul, show (∫ y, productDeriv i e φ (s,y) ∂dx Ω) = 0 from
    space_parts (hs s (Ioo_subset_Icc_self hs')) (hφ.slice s) i, mul_zero]
  rfl

private theorem product_zero_one (i : Fin 2) (hφ : CompactTest Ω r φ)
    (hs : ∀ s ∈ Icc 0 r, ContDiff ℝ ∞ (e s))
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω r))
    (hg : MemLp (Function.uncurry (column i e)) 2 (cylinder Ω r)) :
    NullIntegral (cylinder Ω r) (productDeriv i e φ) := by
  simpa only [one_mul] using product_zero i hφ hs he hg (d := fun _ => 1)
    measurable_const (by simp)

/-- A classical solution in space, Lipschitz at each fixed spatial point
in time, solves the distributional equation. Spatial integration by parts
is applied twice. The drift may be merely measurable. -/
theorem momentum_of_deriv {d : Speed} (hr : 0 < r) (hm : Measurable d)
    (hb : ∀ s, |d s| ≤ 1) (hs : ∀ s ∈ Icc 0 r, ContDiff ℝ ∞ (e s))
    (hl : ∀ y, ∃ L, LipschitzOnWith L (fun s => e s y) (Icc 0 r))
    (hd : ∀ᵐ s ∂volume.restrict (Ioo 0 r), ∀ y,
      HasDerivAt (fun t => e t y) (lap (e s) y - d s • Dx 0 (e s) y) s)
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω r))
    (hg : ∀ i, MemLp (Function.uncurry (fun s => Dx i (e s))) 2 (cylinder Ω r))
    (hh : ∀ i, MemLp (Function.uncurry (fun s => Dx i (Dx i (e s)))) 2 (cylinder Ω r)) :
    Momentum Ω (Ioo 0 r) d e 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  intro φ htest
  have h : CompactTest Ω r φ := ⟨htest.1, htest.2.1, htest.2.2.1⟩
  have hx (i : Fin 2) (s) (h' : s ∈ Icc 0 r) : ContDiff ℝ ∞ (column i e s) :=
    ((hs s h').fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let b := fun s y => lap (e s) y - d s • Dx 0 (e s) y
  have hdm : MemLp (Function.uncurry (fun s y => d s • Dx 0 (e s) y)) 2 (cylinder Ω r) := by
    apply (hg 0).of_le ((hm.comp measurable_fst).aestronglyMeasurable.smul
      (hg 0).aestronglyMeasurable)
    refine ae_of_all _ fun p => ?_
    change ‖d p.1 • Dx 0 (e p.1) p.2‖ ≤ ‖Dx 0 (e p.1) p.2‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  have hbm : MemLp (Function.uncurry b) 2 (cylinder Ω r) := by
    simp only [b, lap, Fin.sum_univ_two]
    exact ((hh 0).add (hh 1)).sub hdm
  let A := fun p : ℝ × Plane => inner ℝ (e p.1 p.2) (timeSource φ p.1 p.2) +
    inner ℝ (b p.1 p.2) (φ p.1 p.2)
  have ht : NullIntegral (cylinder Ω r) A := by
    have hi : Integrable A (cylinder Ω r) :=
      (inner_integrable he h.time.mem).add (inner_integrable hbm h.mem)
    refine ⟨hi, ?_⟩
    rw [integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    refine Eq.trans (integral_congr_ae ?_)
      (time_parts hr h hl (hd.mono fun s hu y => (hu y).differentiableAt) y)
    filter_upwards [hd] with s h'
    simp only [A, b, timeSource, (h' y).deriv]
  have hz := (((ht.add (product_zero 0 h hs he (hg 0) hm hb)).add
    (product_zero_one 0 (h.space 0) hs he (hg 0))).add
    (product_zero_one 1 (h.space 1) hs he (hg 1))).sub
    ((product_zero_one 0 h (hx 0) (hg 0) (hh 0)).add
      (product_zero_one 1 h (hx 1) (hg 1) (hh 1)))
  let f := fun p : ℝ × Plane => inner ℝ (e p.1 p.2)
    (timeSource φ p.1 p.2 + d p.1 • column 0 φ p.1 p.2 + lap (φ p.1) p.2)
  have heq : f = A + (fun p => d p.1 * productDeriv 0 e φ p) +
      productDeriv 0 e (column 0 φ) + productDeriv 1 e (column 1 φ) -
      (productDeriv 0 (column 0 e) φ + productDeriv 1 (column 1 e) φ) := by
    funext p
    simp only [f, A, b, Pi.add_apply, Pi.sub_apply, productDeriv, column, lap,
      Fin.sum_univ_two, inner_add_right, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [← heq] at hz
  have hsupp : Function.support f ⊆ Ioo 0 r ×ˢ univ := by
    rintro ⟨s,y⟩ hp
    refine ⟨?_, mem_univ _⟩
    by_contra hn
    apply hp
    simp only [f, lap, Fin.sum_univ_two]
    change inner ℝ (e s y) (timeSource φ s y + d s • column 0 φ s y +
      (column 0 (column 0 φ) s y + column 1 (column 1 φ) s y)) = 0
    simp only [h.time.zero hn, (h.space 0).zero hn, ((h.space 0).space 0).zero hn,
      ((h.space 1).space 1).zero hn, smul_zero, add_zero, inner_zero_right]
  unfold cylinder at hz
  rw [Measure.restrict_prod_eq_prod_univ] at hz
  have hf : NullIntegral (volume.prod (dx Ω)) f :=
    ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hz.1,
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun p hp => Classical.byContradiction fun hn => hp (hsupp hn))).symm.trans hz.2⟩
  simpa only [Pi.zero_apply, pair, inner_zero_left, Finset.sum_const_zero, sub_zero] using! hf

end Finn.EnergyTest
