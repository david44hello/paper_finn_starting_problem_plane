-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestartNormLinear
public import Finn.EnergyTestParts
public import Finn.TestedSpace
public import Finn.Entire

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.RestartNorm

/-! Shift the boundary lift to the body force on a constant-drive
interval. Compact spatial support of the test inside the exterior removes
the boundary term even though the lift has nonzero trace. -/

open EnergyTest

variable {Ω : Set Plane} {s t : ℝ} {h : Speed} {E : Field} {φ v : Flow}

private def Null (Ω : Set Plane) (f : ℝ × Plane → ℝ) : Prop :=
  Integrable f (volume.prod (dx Ω)) ∧ (∫ p, f p ∂volume.prod (dx Ω)) = 0

private theorem Null.add {f g : ℝ × Plane → ℝ} (hf : Null Ω f) (hg : Null Ω g) :
    Null Ω (f + g) :=
  ⟨hf.1.add hg.1, by rw [integral_add' hf.1 hg.1, hf.2, hg.2, add_zero]⟩

private theorem Null.sub {f g : ℝ × Plane → ℝ} (hf : Null Ω f) (hg : Null Ω g) :
    Null Ω (f - g) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub' hf.1 hg.1, hf.2, hg.2, sub_zero]⟩

private theorem compact_inner {x y : ℝ × Plane → Vec}
    (hx : Continuous x) (hy : Continuous y) (hc : HasCompactSupport y) :
    Integrable (fun p => inner ℝ (x p) (y p)) :=
  (hx.inner hy).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) (closure_mono
      fun p hp he => hp (by simp [he])))

private def product (E : Field) (φ : Flow) (i : Fin 2) (p : ℝ × Plane) :=
  inner ℝ (E p.2) (Dx i (φ p.1) p.2) + inner ℝ (Dx i E p.2) (φ p.1 p.2)

/-- Spatial integration by parts as a spacetime identity. -/
private theorem product_zero (hE : ContDiff ℝ ∞ E) (hφ : Test Ω (Ioo s t) φ) (i : Fin 2) :
    Null Ω (product E φ i) := by
  let f : ℝ × Plane → Vec := fun p => E p.2
  let g := Function.uncurry φ
  let e : ℝ × Plane := (0,axis i)
  have hf : ContDiff ℝ ∞ f := hE.comp contDiff_snd
  have hg : ContDiff ℝ ∞ g := hφ.1
  have hc : HasCompactSupport g := hφ.2.1
  have hu {w : ℝ × Plane → Vec} (hw : ContDiff ℝ ∞ w) :
      Continuous (fun p => fderiv ℝ w p e) :=
    ((hw.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := e))).continuous
  have hi := compact_inner hf.continuous (hu hg) (hc.fderiv_apply ℝ e)
  have hj := compact_inner (hu hf) hg.continuous hc
  have : (volume : Measure (ℝ × Plane)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := f) (g := g) (v := e) hj hi
    (compact_inner hf.continuous hg.continuous hc)
    (fun p _ => hf.differentiable (by simp) p) (fun p _ => hg.differentiable (by simp) p)
  have hfg : product E φ i = fun p => inner ℝ (f p) (fderiv ℝ g p e) +
      inner ℝ (fderiv ℝ f p e) (g p) := by
    funext p
    have h₁ := ((hE.differentiable (by simp) p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).fderiv
    have h₂ := ((hg.differentiable (by simp) p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))).fderiv
    have h₃ : fderiv ℝ f p e = Dx i E p.2 :=
      congrArg (fun L : (ℝ × Plane) →L[ℝ] Vec => L e) h₁
    have h₄ : Dx i (φ p.1) p.2 = fderiv ℝ g p e :=
      congrArg (fun L : Plane →L[ℝ] Vec => L (axis i)) h₂
    rw [product, h₃, h₄]
    rfl
  have hμ : volume.prod (dx Ω) = (volume : Measure (ℝ × Plane)).restrict (univ ×ˢ Ω) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [Null, hμ, hfg]
  refine ⟨(hi.add hj).restrict, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_add hi hj]
  · exact add_eq_zero_iff_eq_neg.mpr hp
  · intro p h
    have hz : p ∉ tsupport g := fun hp => h ⟨mem_univ _,(hφ.2.2.1 hp).2⟩
    simp [fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]

private theorem lift_null (hE : Lift E) (ht : 0 < t) (hφ : Test Ω (Ioo 0 t) φ) :
    Null Ω (density unitDrive (fun _ => E) (fun _ => Dx 0 E - lap E) 0 φ) := by
  let e : Flow := fun _ => E
  have hs : SmoothTest univ E := ⟨hE.1,hE.2.1,subset_univ _⟩
  have ht₀ : timeSource e = 0 := by ext; simp [timeSource,e]
  have he : MemLp (Function.uncurry e) 2 (cylinder Ω t) :=
    ((Tested.lift_memLp (p := 2) hE).restrict Ω).comp_snd (volume.restrict (Ioo 0 t))
  have hd (i) : MemLp (Function.uncurry (fun r => Dx i (e r))) 2 (cylinder Ω t) := by
    have hm : MemLp (Dx i E) 2 volume :=
      (Tested.smooth_Dx hs i).1.continuous.memLp_of_hasCompactSupport
        (Tested.smooth_Dx hs i).2.1
    exact (hm.restrict Ω).comp_snd (volume.restrict (Ioo 0 t))
  have h : Null Ω (density unitDrive e (timeSource e) (flux unitDrive e) φ) :=
    correction_parts ht (fun _ _ => hE.1) (fun y =>
      ⟨0, (LipschitzWith.const (E y)).lipschitzOnWith⟩)
      (ae_of_all _ fun _ _ => differentiableAt_const _) he
      (by rw [ht₀]; exact MemLp.zero) hd unitDrive φ hφ
  have hn := ((h.add (product_zero hE.1 hφ 0)).sub
    (product_zero (Tested.smooth_Dx hs 0).1 hφ 0)).sub
    (product_zero (Tested.smooth_Dx hs 1).1 hφ 1)
  refine Eq.mp (congrArg (Null Ω) ?_) hn
  funext p
  simp only [ht₀, Pi.sub_apply, Pi.add_apply, density, product, flux, grad, pair, lap,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
    inner_zero_left, inner_neg_left, inner_sub_left, inner_add_left, e,
    show unitDrive p.1 = 1 from rfl, one_smul]
  ring

/-- The lift is constant on the observation window. Its weak equation
therefore has the additional body force ∂₁E - ΔE. -/
theorem lifted_forcing (hE : Lift E) (hh : Start h) (hv : WeakSolution Ω E h 0 v)
    (hs : 1 ≤ s) (hst : s < t) (φ : Flow) (hφ : Test Ω (Ioo s t) φ) :
    let z : Flow := fun r => v r + h r • E
    let b : Flow := fun _ => Dx 0 E - lap E
    Integrable (density unitDrive z b (negativeProduct v v) φ) (volume.prod (dx Ω)) ∧
    (∫ p, density unitDrive z b (negativeProduct v v) φ p ∂volume.prod (dx Ω)) = 0 := by
  have hs₀ := zero_le_one.trans hs
  have hφ' : Test Ω (Ioo 0 t) φ :=
    ⟨hφ.1,hφ.2.1,hφ.2.2.1.trans (prod_mono_left (Ioo_subset_Ioo_left hs₀)),hφ.2.2.2⟩
  have hφ'' : Test Ω (Ioi 0) φ :=
    ⟨hφ.1,hφ.2.1,hφ'.2.2.1.trans (prod_mono_left Ioo_subset_Ioi_self),hφ.2.2.2⟩
  have h₁ : Null Ω (density h v 0 (negativeProduct v v) φ) := by
    unfold Null density
    simpa only [negativeProduct, Pi.zero_apply, inner_zero_left, add_zero]
      using hv.2.2.2.2 φ hφ''
  have h₂ := lift_null hE (hs₀.trans_lt hst) hφ'
  have he : density unitDrive (fun r => v r + h r • E) (fun _ => Dx 0 E - lap E)
      (negativeProduct v v) φ = density h v 0 (negativeProduct v v) φ +
      density unitDrive (fun _ => E) (fun _ => Dx 0 E - lap E) 0 φ := by
    funext p
    by_cases hr : p.1 ∈ Ioo s t
    · have h₃ := hh.2.2.2 _ (hs.trans hr.1.le)
      simp only [density, Pi.add_apply, Pi.zero_apply, h₃, show unitDrive p.1 = 1 from rfl,
        one_smul, inner_add_left, inner_zero_left, pair, Finset.sum_const_zero]
      ring
    · have hoff (y : Plane) : (p.1,y) ∉ tsupport (Function.uncurry φ) :=
        fun hy => hr (hφ.2.2.1 hy).1
      have hz : φ p.1 = 0 := funext fun y =>
        image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) (hoff y)
      have ht : (fun r => φ r p.2) =ᶠ[𝓝 p.1] (0 : ℝ → Vec) :=
        (notMem_tsupport_iff_eventuallyEq.mp (hoff p.2)).comp_tendsto
          (continuousAt_id.prodMk_nhds continuousAt_const)
      have hdx (i) : Dx i (0 : Field) = 0 := by ext; simp [Dx]
      simp [density, ht.deriv_eq, hz, lap, grad, pair, hdx]
  change Null Ω _
  rw [he]
  exact h₁.add h₂

end Finn.RestartNorm

