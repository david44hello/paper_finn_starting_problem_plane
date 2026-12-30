-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CutoffProof
public import Finn.Geometry
public import Finn.Weak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.Cutoff

open Finn.Geometry

/-! ### Stream representation on the whole plane

For a divergence-free velocity the rotated one-form is closed. Apply the
Poincaré lemma on the plane and fix the additive constant at the origin. -/

variable {g : Field} {ψ χ : Plane → ℝ} {a C : ℝ} {y : Plane}

private def rotated : Vec →L[ℝ] Plane →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem rotated_apply (v : Vec) (z : Plane) :
    rotated v z = v 0 * z.2 - v 1 * z.1 := rfl

private theorem fderiv_axes (g : Field) (y z : Plane) :
    fderiv ℝ g y z = z.1 • Dx 0 g y + z.2 • Dx 1 g y := by
  have hz : z = z.1 • axis 0 + z.2 • axis 1 := by
    ext <;> simp [axis]
  calc
    _ = fderiv ℝ g y (z.1 • axis 0 + z.2 • axis 1) := congrArg (fderiv ℝ g y) hz
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

private theorem rotated_symmetric (hg : Differentiable ℝ g) (hd : ∀ y, divV g y = 0)
    (y u v : Plane) :
    fderiv ℝ (rotated ∘ g) y u v = fderiv ℝ (rotated ∘ g) y v u := by
  have h := hd y
  rw [divV, Fin.sum_univ_two] at h
  rw [(rotated.hasFDerivAt.comp y (hg y).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, rotated_apply, fderiv_axes g y u, fderiv_axes g y v,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (u.1 * v.2 - v.1 * u.2) * h

/-- A smooth divergence-free field on the whole plane has a smooth stream
function, normalized at the origin. Its support need not be compact. -/
theorem exists_stream (hg : ContDiff ℝ ∞ g) (hd : ∀ y, divV g y = 0) :
    ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ streamVelocity ψ = g := by
  have hω : ContDiff ℝ ∞ (rotated ∘ g) := rotated.contDiff.comp hg
  obtain ⟨f, hf⟩ := (convex_univ : Convex ℝ (univ : Set Plane))
    |>.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
      (hω.differentiable (by simp)).differentiableOn
      (fun y _ => rotated_symmetric (hg.differentiable (by simp)) hd y)
  let ψ := fun y => f y - f 0
  have hψ (y : Plane) : HasFDerivAt ψ (rotated (g y)) y :=
    (hf y (mem_univ _)).sub_const _
  have he : fderiv ℝ ψ = rotated ∘ g := funext fun y => (hψ y).fderiv
  refine ⟨ψ, contDiff_infty_iff_fderiv.mpr ⟨fun y => (hψ y).differentiableAt,
    he.symm ▸ hω⟩, sub_self _, ?_⟩
  funext y
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, he, rotated_apply, axis]

/-! ### The cutoff acts on the stream, preserving the divergence constraint. -/

private theorem stream_product (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) (y : Plane) :
    streamVelocity (χ * ψ) y =
      χ y • streamVelocity ψ y + ψ y • streamVelocity χ y := by
  have h := fderiv_mul (hχ.differentiable (by simp) y) (hψ.differentiable (by simp) y)
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, h]
  ring

private theorem Good.stream_zero (h : Good a C χ)
    (hy : ¬ (a ≤ radius y ∧ radius y ≤ Real.sqrt a)) : streamVelocity χ y = 0 := by
  ext i
  fin_cases i <;> simp [streamVelocity, h.first_zero _ y hy]

theorem Good.stream_outer (h : Good a C χ) (hψ : ContDiff ℝ ∞ ψ)
    (hy : Real.sqrt a < radius y) : streamVelocity (χ * ψ) y = streamVelocity ψ y := by
  rw [stream_product h.smooth hψ, h.outer y hy.le, h.stream_zero (fun hr => hy.not_ge hr.2)]
  simp

/-- The stream itself need not have compact support. Outside the cutoff disk
its velocity is unchanged, and on an open disk around zero the product vanishes. -/
theorem Good.punctured_test (h : Good a C χ) (ha : 0 < a) (hψ : ContDiff ℝ ∞ ψ)
    (hg : HasCompactSupport (streamVelocity ψ)) : Weak.test (streamVelocity (χ * ψ)) := by
  refine ⟨⟨smooth_streamVelocity (h.smooth.mul hψ), ?_, ?_⟩,
    divV_streamVelocity (h.smooth.mul hψ)⟩
  · apply HasCompactSupport.intro ((isCompact_closedDisk (Real.sqrt a)).union hg)
    intro y hy
    have ho : Real.sqrt a < radius y := lt_of_not_ge fun h' => hy (Or.inl h')
    rw [h.stream_outer hψ ho]
    exact image_eq_zero_of_notMem_tsupport fun h' => hy (Or.inr h')
  · have hz : (0 : Plane) ∉ tsupport (χ * ψ) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      have hopen : IsOpen (disk a) := isOpen_lt (by unfold radius; fun_prop) continuous_const
      have h0 : (0 : Plane) ∈ disk a := by simpa [disk, radius] using ha
      filter_upwards [hopen.mem_nhds h0] with z hz
      simp [h.inner z hz]
    intro y hy
    rw [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact hz (tsupport_streamVelocity _ hy)

private theorem norm_le_radius (y : Plane) : ‖y‖ ≤ radius y := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg y.2)))
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg y.1)))

private theorem linear_bound (hψ : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, radius y ≤ 1 → ‖ψ y‖ ≤ K * radius y := by
  obtain ⟨K, hK⟩ := hψ.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Plane) 1) (isCompact_closedBall _ _)
  refine ⟨K, K.coe_nonneg, fun y hy => ?_⟩
  have hmem : y ∈ Metric.closedBall (0 : Plane) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_radius y).trans hy
  have h := lipschitzOnWith_iff_norm_sub_le.mp hK hmem
    (Metric.mem_closedBall_self zero_le_one)
  rw [hz, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_le_radius y) K.coe_nonneg)

private theorem stream_norm_le (χ : Plane → ℝ) (y : Plane) :
    ‖streamVelocity χ y‖ ≤ |Dx 1 χ y| + |Dx 0 χ y| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [streamVelocity, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Real.norm_eq_abs]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [mul_nonneg (abs_nonneg (Dx 1 χ y)) (abs_nonneg (Dx 0 χ y))]⟩

private theorem Good.weighted_stream_bound (h : Good a C χ) (ha : 0 < a)
    (hL : 1 ≤ Real.log (1 / a)) (hC : 0 ≤ C) (y : Plane) :
    radius y * ‖streamVelocity χ y‖ ≤ 2 * C := by
  by_cases hy : a ≤ radius y ∧ radius y ≤ Real.sqrt a
  · have hr := ha.trans_le hy.1
    have hp := zero_lt_one.trans_le hL
    calc
      _ ≤ radius y * (C / (radius y * Real.log (1 / a)) + C / (radius y * Real.log (1 / a))) :=
        mul_le_mul_of_nonneg_left ((stream_norm_le χ y).trans
          (add_le_add (h.first 1 y hy.1 hy.2) (h.first 0 y hy.1 hy.2))) hr.le
      _ = 2 * C / Real.log (1 / a) := by rw [← two_mul]; field_simp
      _ ≤ _ := div_le_self (by positivity) hL
  · rw [h.stream_zero hy, norm_zero, mul_zero]
    positivity

/-! ### Uniform velocity error and its shrinking support -/

private theorem Good.error_bound (h : Good a C χ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hL : 1 ≤ Real.log (1 / a)) (hC : 0 ≤ C) (hψ : ContDiff ℝ ∞ ψ)
    {B K : ℝ} (hg : ∀ y, ‖streamVelocity ψ y‖ ≤ B)
    (hK : 0 ≤ K) (hlin : ∀ y, radius y ≤ 1 → ‖ψ y‖ ≤ K * radius y) (y : Plane) :
    ‖(streamVelocity (χ * ψ) - streamVelocity ψ) y‖ ≤
      (closedDisk (Real.sqrt a)).indicator (fun _ => B + K * (2 * C)) y := by
  rw [Pi.sub_apply]
  by_cases hy : radius y ≤ Real.sqrt a
  · rw [indicator_of_mem (show y ∈ closedDisk (Real.sqrt a) from hy)]
    have h₁ : ‖χ y - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (h.range y).2)]
      linarith [(h.range y).1]
    have hr : radius y ≤ 1 := hy.trans (by simpa using Real.sqrt_le_sqrt ha₁)
    rw [stream_product h.smooth hψ, add_sub_right_comm, ← one_smul ℝ (streamVelocity ψ y)]
    simp only [smul_smul, mul_one, ← sub_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (hg y)
    · rw [norm_smul]
      calc
        _ ≤ K * radius y * ‖streamVelocity χ y‖ :=
          mul_le_mul_of_nonneg_right (hlin y hr) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (h.weighted_stream_bound ha hL hC y) hK
  · rw [indicator_of_notMem (show y ∉ closedDisk (Real.sqrt a) from hy),
      h.stream_outer hψ (lt_of_not_ge hy), sub_self, norm_zero]

private theorem volume_closedDisk (ha : 0 ≤ a) :
    volume (closedDisk (Real.sqrt a)) ≤ ENNReal.ofReal (4 * a) := by
  let r := Real.sqrt a
  have hs : closedDisk r ⊆ Icc (-r) r ×ˢ Icc (-r) r := by
    intro y hy
    exact ⟨abs_le.mp ((Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg y.2))).trans hy),
      abs_le.mp ((Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg y.1))).trans hy)⟩
  refine (measure_mono hs).trans_eq ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add,
    ← ENNReal.ofReal_mul (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  congr 1
  unfold r
  nlinarith [Real.sq_sqrt ha]

/-- The velocity error stays uniformly bounded on a set of area at most `4a`.
In particular its L^(4/3) norm is O(a^(3/4)). -/
theorem stream_error_rate (hψ : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0)
    (hg : HasCompactSupport (streamVelocity ψ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ᶠ a : ℝ in 𝓝[>] 0,
      Weak.test (streamVelocity (logarithmic a * ψ)) ∧
      eLpNorm (streamVelocity ψ - streamVelocity (logarithmic a * ψ)) (4 / 3) volume ≤
        D * ENNReal.ofReal (4 * a) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hc⟩ := good_logarithmic
  obtain ⟨B, hB⟩ := hg.exists_bound_of_continuous (smooth_streamVelocity hψ).continuous
  obtain ⟨K, hK, hlin⟩ := linear_bound hψ hz
  refine ⟨‖B + K * (2 * C)‖ₑ, by finiteness, ?_⟩
  have hL : Tendsto (fun a : ℝ => Real.log (1 / a)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)), hL.eventually (eventually_ge_atTop 1)]
    with a ha ha₁ hLa
  have h := hc a ha hLa
  refine ⟨h.punctured_test ha hψ hg, ?_⟩
  rw [eLpNorm_sub_comm]
  have hm := ((smooth_streamVelocity (h.smooth.mul hψ)).continuous.sub
    (smooth_streamVelocity hψ).continuous).aestronglyMeasurable (μ := volume)
  refine (eLpNorm_mono_real hm (h.error_bound ha (le_of_lt ha₁) hLa hC hψ hB hK hlin)).trans ?_
  refine (eLpNorm_indicator_const_le _ _
    (isCompact_closedDisk _).measurableSet.nullMeasurableSet).trans ?_
  rw [show 1 / (4 / 3 : ℝ≥0∞).toReal = 3 / 4 by norm_num]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (volume_closedDisk (le_of_lt ha)) (by norm_num))

/-- Cutting off the normalized stream gives punctured test velocities converging
in L^(4/3) as the inner radius tends to zero through positive values. -/
theorem stream_approximation (hψ : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0)
    (hg : HasCompactSupport (streamVelocity ψ)) :
    (∀ᶠ a : ℝ in 𝓝[>] 0, Weak.test (streamVelocity (logarithmic a * ψ))) ∧
    Tendsto (fun a => eLpNorm (streamVelocity ψ - streamVelocity (logarithmic a * ψ))
      (4 / 3) volume) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, hD, h⟩ := stream_error_rate hψ hz hg
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := ENNReal.Tendsto.const_mul
    ((ENNReal.tendsto_ofReal (ha.const_mul 4)).ennrpow_const (3 / 4 : ℝ)) (Or.inr hD)
  rw [mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
    mul_zero] at hlim
  exact ⟨h.mono fun _ ha => ha.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) (h.mono fun _ ha => ha.2)⟩

/-- Lemma 6, density at the puncture for whole-plane smooth solenoidal tests. -/
theorem density (hg : SmoothTest univ g) (hd : ∀ y, divV g y = 0) :
    ∃ φ : ℕ → Field, (∀ n, Weak.test (φ n)) ∧
      Tendsto (fun n => eLpNorm (g - φ n) (4 / 3) volume) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hz, rfl⟩ := exists_stream hg.1 hd
  obtain ⟨ht, hlim⟩ := stream_approximation hψ hz hg.2.1
  obtain ⟨a, ha, htest⟩ := exists_seq_forall_of_frequently ht.frequently
  exact ⟨fun n => streamVelocity (logarithmic (a n) * ψ), htest, hlim.comp ha⟩

/-- The point-removal input for the weak detection argument in Lemma 6. -/
theorem pointRemoval :
    ∀ g, SmoothTest univ g → (∀ y, divV g y = 0) →
      ∀ δ : ℝ, 0 < δ → ∃ φ, Weak.test φ ∧ eLpNorm (g - φ) (4 / 3) volume ≤ ENNReal.ofReal δ := by
  intro g hg hd δ hδ
  obtain ⟨φ, hφ, hlim⟩ := density hg hd
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  exact ⟨φ n, hφ n, le_of_lt hn⟩

end Finn.Cutoff
