-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.TraceLimit

/-! The graph closure forces classical zero values on almost all coordinate
lines. Fatou's lemma gives a finite lower limit of their squared L² gradient
norms. Only a frequent bound on each line is needed. -/

def line (i : Fin 2) (x t : ℝ) : Plane := if i = 0 then (t,x) else (x,t)

theorem line_contDiff (i : Fin 2) (x : ℝ) : ContDiff ℝ ∞ (line i x) := by
  unfold line
  fin_cases i <;> simp <;> fun_prop

theorem line_deriv (i : Fin 2) (x t : ℝ) : HasDerivAt (line i x) (axis i) t := by
  unfold line
  fin_cases i
  · simpa [axis] using (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  · simpa [axis] using (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)

private theorem ae_line (i : Fin 2) {P : Plane → Prop} (h : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ x ∂volume, ∀ᵐ t ∂volume, P (line i x t) := by
  rw [Measure.volume_eq_prod] at h
  fin_cases i
  · exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  · exact Measure.ae_ae_of_ae_prod h

private theorem grad_cont {f : Field} (hf : ContDiff ℝ ∞ f) : Continuous (grad f) :=
  continuous_pi fun _ => (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem grad_support {Ω : Set Plane} {f : Field} (hf : SmoothTest Ω f) :
    Function.support (grad f) ⊆ Ω := by
  intro y hy
  by_contra hout
  apply hy
  funext i
  exact not_not.mp fun h => hout (hf.2.2 (tsupport_fderiv_apply_subset ℝ (axis i)
    (subset_tsupport (Dx i f) h)))

/-- A uniform bound in the plane gives a line-dependent frequent bound. -/
private theorem line_bound (i : Fin 2) {f : ℕ → Field} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hb : ∀ᶠ n in atTop, eLpNorm (grad (f n)) 2 volume ≤ B) :
    ∀ᵐ x ∂volume, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∃ᶠ n in atTop, eLpNorm (grad (f n) ∘ line i x) 2 volume ≤ C := by
  let g (n : ℕ) (z : Plane) := ‖grad (f n) z‖ₑ ^ 2
  let A (n : ℕ) (x : ℝ) := ∫⁻ t, g n (line i x t)
  have hg (n) : Measurable (g n) := (grad_cont (hf n)).measurable.eNorm.pow_const _
  have hm (n) : Measurable (A n) := by
    fin_cases i
    · exact (hg n).lintegral_prod_left'
    · exact (hg n).lintegral_prod_right'
  have he (n) : (∫⁻ x, A n x) = eLpNorm (grad (f n)) 2 volume ^ 2 := by
    have he' : eLpNorm (grad (f n)) 2 volume ^ 2 = ∫⁻ z, g n z := by
      simpa [g] using eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2)
        two_ne_zero (grad_cont (hf n)).aestronglyMeasurable
    rw [he',Measure.volume_eq_prod]
    fin_cases i
    · exact (lintegral_prod_symm _ (hg n).aemeasurable).symm
    · exact (lintegral_prod _ (hg n).aemeasurable).symm
  have hfin : (∫⁻ x, liminf (fun n => A n x) atTop) < ⊤ := by
    refine (lintegral_liminf_le hm).trans_lt (lt_of_le_of_lt ?_
      (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hB) (n := 2)))
    apply liminf_le_of_frequently_le'
    exact hb.frequently.mono fun n hn => (he n).trans_le (pow_le_pow_left₀ (by simp) hn 2)
  filter_upwards [ae_lt_top (Measurable.liminf hm) hfin.ne] with x hx
  obtain ⟨D,hD,hDt⟩ := exists_between hx
  refine ⟨D ^ (1/2:ℝ), (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hDt.ne).ne, ?_⟩
  refine (frequently_lt_of_liminf_lt (by isBoundedDefault) hD).mono fun n hn => ?_
  have hm' := ((grad_cont (hf n)).comp (line_contDiff i x).continuous)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num)
    hm'.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow hn.le (by norm_num)

/-- One-dimensional Cauchy-Schwarz estimate, with either order of endpoints. -/
private theorem line_estimate (i : Fin 2) (x r t : ℝ) {f : Field}
    (hf : ContDiff ℝ ∞ f) :
    ‖f (line i x t) - f (line i x r)‖ₑ ≤
      eLpNorm (grad f ∘ line i x) 2 volume * ENNReal.ofReal |t-r| ^ (1/2:ℝ) := by
  let g := f ∘ line i x
  let G := grad f ∘ line i x
  have hc : ContDiff ℝ 1 g := (hf.comp (line_contDiff i x)).of_le (by simp)
  have hg : Continuous G := (grad_cont hf).comp (line_contDiff i x).continuous
  have h : ‖g t - g r‖ₑ ≤ ∫⁻ s in uIcc r t, ‖deriv g s‖ₑ := by
    rcases le_total r t with h|h
    · rw [uIcc_of_le h]
      exact eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hc.contDiffOn h
    · rw [uIcc_of_ge h, eNorm_sub_rev]
      exact eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hc.contDiffOn h
  refine h.trans (le_trans (b := ∫⁻ s in uIcc r t, ‖G s‖ₑ) (lintegral_mono ?_) ?_)
  · intro s
    have hd : HasDerivAt g (G s i) s :=
      ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (line_deriv i x s)
    change ‖deriv g s‖ₑ ≤ ‖G s‖ₑ
    rw [hd.deriv]
    exact eNorm_le_iff_norm_le.mpr (norm_le_pi_norm (G s) i)
  rw [← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hg.aestronglyMeasurable).trans ?_
  rw [Measure.restrict_apply_univ, Real.volume_interval, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, show (1:ℝ)/1 - 1/2 = 1/2 by norm_num]
  exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _

private theorem line_zero {Ω : Set Plane} (ho : IsOpen Ω) {F : Field}
    (hc : ContinuousOn F (closure Ω)) {f : ℕ → Field} (hf : ∀ n, SmoothTest Ω (f n))
    {i : Fin 2} {x : ℝ}
    (hlim : ∀ᵐ t ∂volume, line i x t ∈ Ω →
      Tendsto (fun n => f n (line i x t)) atTop (𝓝 (F (line i x t))))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∃ᶠ n in atTop, eLpNorm (grad (f n) ∘ line i x) 2 volume ≤ C)
    {r : ℝ} (hr : r ∈ frontier (line i x ⁻¹' Ω)) : F (line i x r) = 0 := by
  let A := line i x ⁻¹' Ω
  have hl := (line_contDiff i x).continuous
  have hA : IsOpen A := ho.preimage hl
  have hout : line i x r ∉ Ω := by
    have hnot : r ∉ interior A := hr.2
    rwa [hA.interior_eq] at hnot
  let b (t : ℝ) := C * ENNReal.ofReal |t-r| ^ (1/2:ℝ)
  have hbc : Continuous b := (ENNReal.continuous_const_mul hC).comp
    (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp (by fun_prop)))
  let a (t : ℝ) := ‖F (line i x t)‖ₑ
  have ha : ContinuousOn a (closure A) :=
    (hc.comp hl.continuousOn ((show MapsTo (line i x) A Ω from fun _ h => h).closure hl)).eNorm
  have he : (fun t => max (a t) (b t)) =ᵐ[volume.restrict A] b := by
    filter_upwards [ae_restrict_mem hA.measurableSet, ae_restrict_of_ae hlim] with t ht ht'
    apply max_eq_right
    refine le_of_tendsto_of_frequently (ht' ht).eNorm (hb.mono fun n hn => ?_)
    have hz : f n (line i x r) = 0 := by
      by_contra hne
      exact hout ((hf n).2.2 (subset_tsupport _ hne))
    have h := line_estimate i x r t (hf n).1
    rw [hz,sub_zero] at h
    exact h.trans (mul_le_mul_left hn _)
  have hsup : ContinuousOn (fun t => max (a t) (b t)) (closure A) := ha.sup hbc.continuousOn
  have he' := Measure.eqOn_open_of_ae_eq he hA (hsup.mono subset_closure) hbc.continuousOn
  have he'' := he'.of_subset_closure hsup hbc.continuousOn subset_closure
    (Subset.rfl) (show r ∈ closure A from hr.1)
  have hz := (le_max_left (a r) (b r)).trans_eq he''
  simpa [a,b,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] using hz

/-- Every boundary point of the one-dimensional fluid section has zero
trace for almost every transverse coordinate, in either direction. -/
theorem slice_trace {Ω : Set Plane} (ho : IsOpen Ω) {z F : Field} {G : Force}
    (hz : ZeroTrace Ω z G) (hc : ContinuousOn F (closure Ω))
    (he : z =ᵐ[dx Ω] F) (i : Fin 2) :
    ∀ᵐ x ∂volume, ∀ r ∈ frontier (line i x ⁻¹' Ω), F (line i x r) = 0 := by
  obtain ⟨_,hG,f,hf,hfLim,hgLim⟩ := hz
  obtain ⟨σ,hσ,hlim⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hfLim).exists_seq_tendsto_ae
  have hlim' : ∀ᵐ y ∂volume, y ∈ Ω → Tendsto (fun n => f (σ n) y) atTop (𝓝 (F y)) := by
    apply ae_imp_of_ae_restrict
    filter_upwards [hlim,he] with y hy hy'
    rwa [← hy']
  have hb : ∀ᶠ n in atTop, eLpNorm (grad (f (σ n))) 2 volume ≤ 1 + eLpNorm G 2 (dx Ω) := by
    filter_upwards [(hgLim.comp hσ.tendsto_atTop).eventually (gt_mem_nhds zero_lt_one)]
      with n hn
    have hg := grad_cont (hf (σ n)).1
    rw [← eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable (grad_support (hf (σ n)))]
    refine le_trans ?_ (add_le_add_left hn.le _)
    simpa only [sub_add_cancel, Function.comp_apply, dx] using
      (eLpNorm_add_le (μ := dx Ω) (f := grad (f (σ n)) - G) (g := G)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  filter_upwards [ae_line i hlim', line_bound i (fun n => (hf (σ n)).1)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hG.eLpNorm_ne_top⟩) hb]
    with x hx hx'
  obtain ⟨C,hC,hb'⟩ := hx'
  exact fun _ hr => line_zero ho hc (fun n => hf (σ n)) hx hC hb' hr

end Finn.TraceLimit
