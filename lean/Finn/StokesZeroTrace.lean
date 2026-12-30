-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.GraphFinish
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Finn.StokesZeroTrace

open StokesColumnProof GraphApprox

/-! Whole-plane tests identify the derivatives of the zero extension.
Mollifying both columns first gives the initial approximations for the
boundary cover, without assuming graph density for the given field. -/

variable {Ω C : Set Plane} {v : Field} {D : Force}

open ContinuousLinearMap in
private theorem column (b : ContDiffBump (0 : Plane)) (i : Fin 2) {w : Field}
    (hv : LocallyIntegrable v) (hw : LocallyIntegrable w)
    (hd : ∀ g, SmoothTest univ g → pairing univ w g = -pairing univ v (Dx i g)) :
    Dx i (mollify b v) = mollify b w := by
  let L : Vec →L[ℝ] ℝ →L[ℝ] Vec := (lsmul ℝ ℝ).flip
  have hk : SmoothTest univ (b.normed volume) :=
    ⟨b.contDiff_normed, b.hasCompactSupport_normed, subset_univ _⟩
  have hk₁ : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have hc := hk.2.1
  funext x
  have he : Dx i (mollify b v) x = ∫ y, Dx i (b.normed volume) (x-y) • v y := by
    unfold Dx mollify
    rw [← convolution_flip, (hc.hasFDerivAt_convolution_right L hv hk₁ x).fderiv,
      convolution_precompR_apply L hv (hc.fderiv ℝ) (hk₁.continuous_fderiv one_ne_zero)]
    rfl
  have hi : Integrable (fun y => Dx i (b.normed volume) (x-y) • v y) :=
    (hc.fderiv_apply ℝ (axis i)).convolutionExists_right L hv
      (Vorticity.smooth_Dx hk.1 i).continuous x
  have hj : Integrable (fun y => b.normed volume (x-y) • w y) :=
    hc.convolutionExists_right L hw b.continuous_normed x
  rw [he, mollify, convolution_lsmul_swap]
  apply ext_inner_left ℝ
  intro c
  rw [← integral_inner hi, ← integral_inner hj]
  have ht := PlaneUnique.reflect_test hk x
  have hg : SmoothTest univ (fun y => b.normed volume (x-y) • c) :=
    ⟨ht.1.smul contDiff_const, ht.2.1.smul_right, subset_univ _⟩
  have hdx (y : Plane) : Dx i (fun z => b.normed volume (x-z) • c) y =
      -(Dx i (b.normed volume) (x-y) • c) := by
    rw [Dx, fderiv_smul_const (ht.1.differentiable (by simp) y)]
    change Dx i (fun z => b.normed volume (x-z)) y • c = _
    rw [PlaneUnique.Dx_reflect hk, neg_smul]
  have h := hd _ hg
  simp only [pairing, dx, Measure.restrict_univ, hdx, inner_neg_right, integral_neg, neg_neg] at h
  simpa only [real_inner_smul_right, real_inner_comm c] using h.symm

private theorem tensor_bound (hD : MemLp D 2 volume) :
    eLpNorm D 2 volume ≤
      eLpNorm (fun y => D y 0) 2 volume + eLpNorm (fun y => D y 1) 2 volume := by
  rw [← eLpNorm_norm _ (hD.eval 0).aestronglyMeasurable,
    ← eLpNorm_norm _ (hD.eval 1).aestronglyMeasurable]
  refine (eLpNorm_mono hD.aestronglyMeasurable ?_).trans (eLpNorm_add_le one_le_two)
  intro y
  rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  fin_cases i
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

private theorem gradient_limit {B : ℕ → ContDiffBump (0 : Plane)}
    (hB : Tendsto (fun n => (B n).rOut) atTop (𝓝 0))
    (hv : MemLp v 2 volume) (hD : MemLp D 2 volume)
    (hd : ∀ (i : Fin 2) (g : Field), SmoothTest univ g →
      pairing univ (fun y => D y i) g = -pairing univ v (Dx i g)) :
    Tendsto (fun n => eLpNorm (grad (mollify (B n) v) - D) 2 volume) atTop (𝓝 0) := by
  have he (n : ℕ) (i : Fin 2) := column (B n) i (hv.locallyIntegrable one_le_two)
    ((hD.eval i).locallyIntegrable one_le_two) (hd i)
  have hm (n : ℕ) : MemLp (grad (mollify (B n) v)) 2 volume := by
    refine memLp_pi_iff.mpr fun i => ?_
    change MemLp (Dx i (mollify (B n) v)) 2 volume
    rw [he]
    exact mollify_mem (B n) one_le_two (by finiteness) (hD.eval i)
  have ht (i : Fin 2) :
      Tendsto (fun n => eLpNorm (Dx i (mollify (B n) v) - fun y => D y i) 2 volume)
        atTop (𝓝 0) := by
    simp_rw [he]
    exact mollify_limit hB one_le_two (by finiteness) (hD.eval i)
  have h := (ht 0).add (ht 1)
  rw [zero_add] at h
  exact tendsto_const_nhds.squeeze h (fun _ => bot_le) fun n =>
    tensor_bound ((hm n).sub hD)

private theorem parts_indicator (hΩ : MeasurableSet Ω)
    (hparts : ∀ (i : Fin 2) (g : Field), SmoothTest univ g →
      pairing Ω (fun y => D y i) g = -pairing Ω v (Dx i g)) :
    ∀ (i : Fin 2) (g : Field), SmoothTest univ g →
      pairing univ (fun y => Ω.indicator D y i) g = -pairing univ (Ω.indicator v) (Dx i g) := by
  intro i g hg
  have hp (w φ : Field) : pairing univ (Ω.indicator w) φ = pairing Ω w φ := by
    simpa only [pairing, dx, Measure.restrict_univ, Weak.dot] using
      Tested.dot_indicator_left hΩ w φ
  have he : (fun y => Ω.indicator D y i) = Ω.indicator (fun y => D y i) := by
    funext y
    by_cases hy : y ∈ Ω <;> simp [hy]
  rw [he, hp, hp, hparts i g hg]

open Metric in
private theorem away {δ : ℝ} (hδ : 0 < δ) (hC : thickening δ C ⊆ Ωᶜ)
    (b : ContDiffBump (0 : Plane)) (hb : b.rOut ≤ δ/2) (v : Field) :
    Disjoint (tsupport (mollify b (Ω.indicator v))) C := by
  refine Set.disjoint_left.mpr fun x hx hxC => ?_
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [ball_mem_nhds x (half_pos hδ)] with y hy
  have hz (z : Plane) (hz : z ∈ ball x δ) : Ω.indicator v z = 0 :=
    indicator_of_notMem (hC (ball_subset_thickening hxC δ hz)) _
  have hy₀ := hz y (ball_subset_ball (half_lt_self hδ).le hy)
  refine (ContDiffBump.normed_convolution_eq_right (φ := b) (μ := volume)
    (g := Ω.indicator v) (x₀ := y) ?_).trans hy₀
  intro z hzy
  rw [hy₀]
  apply hz
  exact mem_ball.mpr ((dist_triangle z y x).trans_lt
    ((add_lt_add ((mem_ball.mp hzy).trans_le hb) (mem_ball.mp hy)).trans_eq (add_halves δ)))

/-- The mollifier radius can be chosen small enough to keep any given
compact subset of the interior of the obstacle free of support. -/
private theorem initial (hk : IsCompact C) (hC : C ⊆ interior Ωᶜ)
    (hv : MemLp (Ω.indicator v) 2 volume) (hs : Solenoidal univ (Ω.indicator v))
    (hD : MemLp D 2 volume)
    (hd : ∀ (i : Fin 2) (g : Field), SmoothTest univ g →
      pairing univ (fun y => D y i) g = -pairing univ (Ω.indicator v) (Dx i g)) :
    Fits (Ω.indicator v) D C := by
  obtain ⟨δ, hδ, hsub⟩ := hk.exists_thickening_subset_open isOpen_interior hC
  let r (n : ℕ) := min (δ/2) (size n)
  have hr (n : ℕ) : 0 < r n := lt_min (half_pos hδ) (size_pos n)
  let B : ℕ → ContDiffBump (0 : Plane) :=
    fun n => ⟨r n/2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hB : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr n).le) (fun _ => min_le_right _ _) size_lim
  have hi := hv.locallyIntegrable one_le_two
  refine fits_of_limit (u := fun n => mollify (B n) (Ω.indicator v)) ?_
    (mollify_limit hB one_le_two (by finiteness) hv) (gradient_limit hB hv hD hd)
  exact fun n => ⟨mollify_smooth (B n) hi, GraphMollify.divergence (B n) hi hs,
    away hδ (hsub.trans interior_subset) (B n) (min_le_left _ _) v⟩

private theorem restrict_limit {X : Type} [NormedAddCommGroup X]
    {f : Plane → X} {u : ℕ → Plane → X} (hΩ : MeasurableSet Ω)
    (h : Tendsto (fun n => eLpNorm (u n - Ω.indicator f) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n - f) 2 (dx Ω)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze h (fun _ => zero_le) fun n => ?_
  have he : f =ᵐ[dx Ω] Ω.indicator f := by
    filter_upwards [ae_restrict_mem hΩ] with y hy
    exact (indicator_of_mem hy _).symm
  rw [eLpNorm_congr_ae ((EventuallyEq.rfl (f := u n)).sub he)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- Whole-plane integration by parts for both columns of the gradient
implies the zero-trace graph condition on the scaled smooth exterior. -/
theorem zeroTrace {K : Set Plane} (hK : Body K) {a : ℝ} (ha : 0 < a)
    {v : Field} {D : Force} (hv : Datum (exterior K a) v)
    (hD : MemLp D 2 (dx (exterior K a)))
    (hparts : ∀ (i : Fin 2) (g : Field), SmoothTest univ g →
      pairing (exterior K a) (fun y => D y i) g = -pairing (exterior K a) v (Dx i g)) :
    ZeroTrace (exterior K a) v D := by
  have hk : IsCompact (exterior K a)ᶜ := by
    rw [exterior, compl_compl]
    exact hK.2.2.1.image (by fun_prop)
  have hm := Tested.measurable_exterior hK a
  have hv' := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hv.1
  have hD' := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hD
  have h : Fits ((exterior K a).indicator v) ((exterior K a).indicator D) (exterior K a)ᶜ := by
    refine cover hk ?_ _ ?_ ?_
    · intro x hx
      obtain ⟨U, d, δ, hU, hx', hδ, he⟩ := GraphInward.inward hK ha hx
      exact patch hU hx' hδ he
    · intro C hc hsub
      exact initial hc hsub hv' (FarSource.solenoidal_extend hm hv.2) hD'
        (parts_indicator hm hparts)
    · intro C _ _ p ih
      exact shift hv' hD' p ih
  obtain ⟨u, hu, h₁, h₂⟩ := compactify hk hv' hD' h
  rw [compl_compl] at hu
  exact ⟨hv.1, hD, u, fun n => (hu n).1, restrict_limit hm h₁, restrict_limit hm h₂⟩

end Finn.StokesZeroTrace
