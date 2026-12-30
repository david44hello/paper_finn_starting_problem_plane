-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TranslateLimit
public import Finn.Smoothing
public import Finn.RestartNormDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! Spatial estimates for §5. Bounds on a mild representative are obtained
one time slice at a time. In particular we do not assume that it is jointly
measurable. -/

variable {K Ω : Set Plane} {a s t : ℝ} {E u f : Field} {h : Speed} {v : Flow}
  {M B D q : ℝ≥0∞}

/-- With the drift transferred to the right hand side. -/
def G (E u : Field) : Force := -tensor u u - tensor (u + E) (fun _ => e₁)

/-- All exponents here are allowed, including infinity. -/
theorem lift_mem (Ω : Set Plane) (hE : Lift E) (q : ℝ≥0∞) : MemLp E q (dx Ω) :=
  (show MemLp E q volume from hE.1.continuous.memLp_of_hasCompactSupport hE.2.1).restrict Ω

structure Slice (Ω : Set Plane) (E u : Field) (M : ℝ≥0∞) : Prop where
  two : MemLp u 2 (dx Ω)
  sol : Solenoidal Ω (u + E)
  size : sizeX Ω u ≤ M

theorem slice (hfar : far ⊆ Ω) (hh : Start h) (hv : WeakSolution Ω E h 0 v)
    (ht : 1 ≤ t) (he : v t =ᵐ[dx Ω] u) : Slice Ω E u (flowSize Ω v) := by
  have ht₀ := zero_le_one.trans ht
  refine ⟨(hv.1.1 t ht₀).ae_eq he, ?_, ?_⟩
  · have hs := hv.2.2.1 t ht₀
    rw [hh.2.2.2 t ht, one_smul] at hs
    intro φ hφ
    rw [← hs φ hφ]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    simp only [Pi.add_apply,hy]
  · rw [← LocalLimit.sizeX_congr hfar he]
    exact le_iSup (fun r => sizeX Ω (v r)) t

theorem Slice.four (p : Slice Ω E u M) : eLpNorm u 4 (dx Ω) ≤ 4 * M :=
  (Smoothing.four_le_sizeX p.two.aestronglyMeasurable).trans (mul_le_mul_right p.size _)

theorem Slice.four_mem (p : Slice Ω E u M) (hM : M < ⊤) : MemLp u 4 (dx Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (p.four.trans_lt (by finiteness))

theorem Slice.stress (p : Slice Ω E u M) (hM : M < ⊤) :
    MemLp (-tensor u u) 3 (dx Ω) ∧ tensorNorm Ω (-tensor u u) 3 ≤ 4 * (M * M) := by
  have hb : tensorNorm Ω (-tensor u u) 3 ≤ 4 * (M * M) := by
    have he : sizeZ Ω (-tensor u u) = sizeZ Ω (tensor u u) := by simp [sizeZ,matrixSize]
    refine (Smoothing.tensorNorm_three _ _).trans (mul_le_mul_right ?_ _)
    rw [he]
    exact (product_estimate Ω _ _).trans (mul_le_mul' p.size p.size)
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ?_,hb⟩
  have hm := (Difference.stress_memLp (p.four_mem hM)).aestronglyMeasurable
  refine (eLpNorm_mono_ae_real hm (g := fun y => matrixSize ((-tensor u u) y)) ?_).trans_lt
    (hb.trans_lt (by finiteness))
  refine ae_of_all _ fun y =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖(-tensor u u) y j‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i))

private theorem moment (hm : AEStronglyMeasurable f (dx Ω)) (n : ℕ) (hn : 0 < n) :
    ∫⁻ y, ‖f y‖ₑ ^ n ∂dx Ω = eLpNorm f n (dx Ω) ^ n := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := dx Ω) (p := (n : ℝ≥0))
    (by positivity) hm
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using he.symm

/-- L³ for the drift term on a bounded initial time interval. Only here
will the L² bound depend on the length of that interval. -/
theorem three_le (hf : MemLp f 2 (dx Ω)) (h₂ : eLpNorm f 2 (dx Ω) ≤ D)
    (h₄ : eLpNorm f 4 (dx Ω) ≤ B) :
    eLpNorm f 3 (dx Ω) ≤ (D ^ 2 + B ^ 4) ^ (1/3:ℝ) := by
  have hm := hf.aestronglyMeasurable
  have h2 := moment hm 2 (by decide)
  have h4 := moment hm 4 (by decide)
  norm_num at h2 h4
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hm₂ : AEMeasurable (fun y => ‖f y‖ₑ ^ 2) (dx Ω) := hm.eNorm.pow_const _
  refine (lintegral_mono (g := fun y => ‖f y‖ₑ ^ 2 + ‖f y‖ₑ ^ 4) ?_).trans ?_
  · intro y
    dsimp only
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
    rcases le_total ‖f y‖ₑ 1 with h|h
    · rw [pow_succ]
      exact (mul_le_of_le_one_right' h).trans le_self_add
    · exact (pow_le_pow_right₀ h (show 3 ≤ 4 by decide)).trans le_add_self
  · rw [lintegral_add_left' hm₂,h2,h4]
    exact add_le_add (pow_le_pow_left h₂ _) (pow_le_pow_left h₄ _)

/-- Interpolation on the infinite-volume exterior, with the endpoint
handled separately. -/
def qBound (B D q : ℝ≥0∞) : ℝ≥0∞ :=
  if q = ⊤ then D else (B ^ 4 * D ^ (q.toReal - 4)) ^ (1 / q.toReal)

theorem qBound_finite (hB : B < ⊤) (hD : D < ⊤) (hq : 4 ≤ q) : qBound B D q < ⊤ := by
  unfold qBound
  split
  · exact hD
  next h =>
    have hq' := ENNReal.toReal_mono h hq
    rw [ENNReal.toReal_ofNat] at hq'
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_lt_top (by finiteness)
        (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hq') hD.ne)).ne

theorem q_le (hf : MemLp f 4 (dx Ω)) (h₄ : eLpNorm f 4 (dx Ω) ≤ B)
    (htop : eLpNorm f ⊤ (dx Ω) ≤ D) (hq : 4 ≤ q) :
    eLpNorm f q (dx Ω) ≤ qBound B D q := by
  unfold qBound
  split
  next h => exact h ▸ htop
  next h =>
    have hm := hf.aestronglyMeasurable
    have hq' := ENNReal.toReal_mono h hq
    rw [ENNReal.toReal_ofNat] at hq'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ne_of_gt (lt_of_lt_of_le (by norm_num) hq)) h hm]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have h4 := moment hm 4 (by decide)
    norm_num at h4
    refine (lintegral_mono_ae (g := fun y => ‖f y‖ₑ ^ 4 * D ^ (q.toReal - 4)) ?_).trans ?_
    · filter_upwards [ae_le_eLpNormEssSup (μ := dx Ω) (f := f)] with y hy
      rw [eLpNorm_exponent_top hm] at htop
      conv_lhs => rw [show q.toReal = 4 + (q.toReal - 4) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (sub_nonneg.mpr hq')]
      exact mul_le_mul' (by norm_num) (ENNReal.rpow_le_rpow (hy.trans htop) (sub_nonneg.mpr hq'))
    · rw [lintegral_mul_const'' _ (hm.eNorm.pow_const _),h4]
      exact mul_le_mul_left (pow_le_pow_left h₄ _) _

theorem drift (hf : MemLp f q (dx Ω)) :
    MemLp (tensor f (fun _ => e₁)) q (dx Ω) ∧
    tensorNorm Ω (tensor f (fun _ => e₁)) q = eLpNorm f q (dx Ω) := by
  refine ⟨memLp_pi_iff.mpr fun i => hf.const_smul (e₁ i),?_⟩
  have he : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.norm_eq]
  simp only [tensorNorm, matrixSize_tensor, he, mul_one, eLpNorm_norm _ hf.aestronglyMeasurable]

theorem G_bound {F : Force} (hF : MemLp F q (dx Ω)) (hf : MemLp f q (dx Ω)) (hq : 1 ≤ q) :
    MemLp (F - tensor f (fun _ => e₁)) q (dx Ω) ∧
    tensorNorm Ω (F - tensor f (fun _ => e₁)) q ≤ tensorNorm Ω F q + eLpNorm f q (dx Ω) := by
  obtain ⟨hT,ht⟩ := drift hf
  have hg := hF.sub hT
  refine ⟨hg,?_⟩
  rw [← ht]
  refine le_trans ?_ (eLpNorm_add_le (f := fun y => matrixSize (F y))
    (g := fun y => matrixSize (tensor f (fun _ => e₁) y)) hq)
  refine eLpNorm_mono_real (Window.matrix_memLp hg).aestronglyMeasurable fun y => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ matrixSize _ from Real.sqrt_nonneg _),Pi.sub_apply,
    sub_eq_add_neg]
  have hn (A : Tensor) : matrixSize (-A) = matrixSize A := by simp [matrixSize]
  exact (Rigidity.matrixSize_add_le _ _).trans_eq (by rw [hn]; rfl)

/-- The full G tensor at every q ≥ 4. -/
theorem G_high (hE : Lift E) (hu : MemLp u q (dx Ω)) (hi : MemLp u ⊤ (dx Ω))
    (hq : 1 ≤ q) :
    MemLp (G E u) q (dx Ω) ∧ tensorNorm Ω (G E u) q ≤
      eLpNorm u ⊤ (dx Ω) * eLpNorm u q (dx Ω) + eLpNorm (u + E) q (dx Ω) := by
  have hm : MemLp (tensor u u) q (dx Ω) :=
    memLp_pi_iff.mpr fun i => (hi.eval_piLp i).smul (r := q) hu
  obtain ⟨hg,hb⟩ := G_bound hm.neg (hu.add (lift_mem Ω hE q)) hq
  refine ⟨hg,hb.trans (add_le_add ?_ le_rfl)⟩
  have h := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (μ := dx Ω) (φ := fun y => ‖u y‖)
    (f := fun y => ‖u y‖) q (zero_lt_one.trans_le hq)
  rw [eLpNorm_norm _ hu.aestronglyMeasurable, eLpNorm_norm _ hu.aestronglyMeasurable] at h
  have hn (A : Tensor) : matrixSize (-A) = matrixSize A := by simp [matrixSize]
  simp only [tensorNorm, Pi.neg_apply, hn, matrixSize_tensor]
  exact h

end Finn.Holder
