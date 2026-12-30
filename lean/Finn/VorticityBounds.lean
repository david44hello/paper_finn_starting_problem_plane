-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticitySources

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! Uniform pointwise input to the annular L³ estimates. The constants
are independent of the data, time and obstacle. -/

structure DerivativeBounds (ζ : Scalar) (y : Plane) (C : ℝ) : Prop where
  first : ∀ i, |Dx i ζ y| ≤ C
  second : ∀ i j, |Dx i (Dx j ζ) y| ≤ C
  lap : |Δs ζ y| ≤ C
  third : ∀ i, |Dx i (Δs ζ) y| ≤ C

variable {ζ : Scalar} {C : ℝ} {y : Plane}

theorem Mask.derivatives (hz : Mask ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ band, DerivativeBounds ζ y C := by
  let D := fun y i j => ![Dx i ζ y, Dx i (Dx j ζ) y, Δs ζ y, Dx i (Δs ζ) y]
  have hd : Continuous D := by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
    fin_cases k
    · exact (smooth_Dx hz.smooth i).continuous
    · exact (smooth_Dx (smooth_Dx hz.smooth j) i).continuous
    · exact (smooth_lap hz.smooth).continuous
    · exact (smooth_Dx (smooth_lap hz.smooth) i).continuous
  obtain ⟨K, hK⟩ := compact_band.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨|K| + 1, by positivity, fun y hy => ?_⟩
  have he (i j : Fin 2) (k : Fin 4) : |D y i j k| ≤ |K| + 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans
      ((norm_le_pi_norm _ _).trans ((hK y hy).trans (by linarith [le_abs_self K]))))
  exact ⟨fun i => he i 0 0, fun i j => he i j 1, he 0 0 2, fun i => he i 0 3⟩

private theorem two_sum {a : Fin 2 → ℝ} {K : ℝ} (h : ∀ i, |a i| ≤ K) :
    |∑ i, a i| ≤ 2 * K := by
  rw [Fin.sum_univ_two, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h 0) (h 1))

private theorem prod_bound {a b r s : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ s) : |a * b| ≤ r * s := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem U_bound (u : Vec) (i : Fin 2) : |U u i| ≤ ‖u‖ := by
  unfold U
  split
  · simpa using PiLp.norm_apply_le u 1
  · simpa using PiLp.norm_apply_le u 0

theorem A_bound (G : Tensor) (i j : Fin 2) : |A G i j| ≤ matrixSize G := by
  rw [A, abs_neg]
  have he : matrixSize G = ‖(WithLp.toLp 2 G : PiLp 2 (fun _ : Fin 2 => Vec))‖ :=
    (PiLp.norm_eq_of_L2 _).symm
  rw [he]
  exact (U_bound (G j) i).trans (PiLp.norm_apply_le (WithLp.toLp 2 G) j)

theorem curl_bound (u : Vec) {g : Scalar} (hd : ∀ i, |Dx i g y| ≤ C) :
    |curlTerm u g y| ≤ 2 * (‖u‖ * C) :=
  two_sum fun i => prod_bound (U_bound u i) (hd i)

private theorem comm_bound (hd : DerivativeBounds ζ y C) {a : ℝ} (ha : |a| ≤ 1) :
    |comm ζ a y| ≤ 2 * C := by
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add (by simpa using prod_bound ha (hd.first 0)) hd.lap)

private theorem comm_Dx_bound (hz : Mask ζ) (hd : DerivativeBounds ζ y C)
    {a : ℝ} (ha : |a| ≤ 1) (i : Fin 2) : |Dx i (comm ζ a) y| ≤ 2 * C := by
  have he : ContDiff ℝ ∞ (a • Dx 0 ζ) := (smooth_Dx hz.smooth 0).const_smul a
  rw [comm, Dx_add he (smooth_lap hz.smooth), Dx_scale (smooth_Dx hz.smooth 0), two_mul]
  exact (abs_add_le _ _).trans (add_le_add (by simpa using prod_bound ha (hd.second i 0))
    (hd.third i))

variable {t : ℝ} {h : ℝ → ℝ} {v : Flow} {F : Stress} {ψ : Scalar}

theorem bound_b₀ (hz : Mask ζ) (hd : DerivativeBounds ζ y C) (ha : |h t| ≤ 1) :
    |b₀ ζ h v F t y| ≤ 4 * C * (‖v t y‖ + matrixSize (F t y)) := by
  have hf : |forceTerm (F t y) ζ y| ≤ 2 * (2 * (matrixSize (F t y) * C)) :=
    two_sum fun i => two_sum fun j => prod_bound (A_bound _ i j) (hd.second j i)
  exact (abs_add_le _ _).trans ((add_le_add (curl_bound (v t y) (comm_Dx_bound hz hd ha))
    hf).trans_eq (by ring))

theorem bound_b₁ (hd : DerivativeBounds ζ y C) (ha : |h t| ≤ 1) (i : Fin 2) :
    |b₁ ζ h v F i t y| ≤ 6 * C * ‖v t y‖ + 4 * C * matrixSize (F t y) := by
  have hf (j : Fin 2) : |A (F t y) i j + A (F t y) j i| ≤ 2 * matrixSize (F t y) := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (A_bound _ _ _) (A_bound _ _ _))
  rw [b₁, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    (prod_bound (U_bound (v t y) i) (comm_bound hd ha))
    (prod_bound (by norm_num : |(2:ℝ)| ≤ 2) (curl_bound (v t y) (fun j => hd.second j i)))))
    (two_sum fun j => prod_bound (hf j) (hd.first j))).trans_eq ?_)
  ring

theorem bound_b₂ (hd : DerivativeBounds ζ y C) (i j : Fin 2) :
    |b₂ ζ v i j t y| ≤ 2 * C * ‖v t y‖ :=
  (prod_bound (prod_bound (by norm_num : |(2:ℝ)| ≤ 2) (U_bound (v t y) i))
    (hd.first j)).trans_eq (by ring)

theorem bound_q (hd : DerivativeBounds ζ y C) :
    |q ζ (v t) ψ y| ≤ 4 * C * ‖v t y‖ + C * |ψ y| :=
  (abs_add_le _ _).trans ((add_le_add
    (prod_bound (by norm_num : |(-2:ℝ)| ≤ 2) (curl_bound (v t y) hd.first))
    (prod_bound le_rfl (hd.lap))).trans_eq (by ring))

theorem measurable_annulus : MeasurableSet annulus :=
  (isOpen_Ioo.preimage continuous_radius).measurableSet

theorem finite_annulus : IsFiniteMeasure (dx annulus) := by
  refine ⟨?_⟩
  rw [dx, Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono (show annulus ⊆ Geometry.closedDisk (3/2)
    from fun _ hy => hy.2.le)) (Geometry.isCompact_closedDisk _).measure_lt_top

theorem AnnularStream.memLp {u : Field} {K : ℝ≥0∞} (hs : AnnularStream u ψ K) :
    MemLp ψ 6 (dx annulus) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
    (hs.poincare.trans_lt (ENNReal.mul_lt_top hs.finite hs.sixth.eLpNorm_lt_top))

theorem Mask.bounded (hz : Mask ζ) : MemLp ζ ⊤ volume := by
  refine memLp_top_of_bound hz.smooth.continuous.aestronglyMeasurable 1 (ae_of_all _ ?_)
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (hz.range x).1]
  exact (hz.range x).2

theorem Mask.rot_support (hz : Mask ζ) : tsupport (Geometry.streamVelocity ζ) ⊆ band := by
  refine closure_minimal ?_ compact_band.isClosed
  intro x hx
  by_contra he
  obtain ⟨_, hh⟩ := hz.const_off he
  apply hx
  ext i
  fin_cases i <;> simp [Geometry.streamVelocity, fun j => (Dx_zero hh j).eq_of_nhds]

theorem Mask.rot_bounded (hz : Mask ζ) : MemLp (Geometry.streamVelocity ζ) ⊤ volume :=
  (Geometry.smooth_streamVelocity hz.smooth).continuous.memLp_top_of_hasCompactSupport
    (compact_band.of_isClosed_subset (isClosed_tsupport _) hz.rot_support) _

theorem tilde_memLp {u : Field} {K : ℝ≥0∞} (hz : Mask ζ) (hs : AnnularStream u ψ K)
    (hu : MemLp u 4 volume) : MemLp (tilde ζ u ψ) 4 volume := by
  let _ := finite_annulus
  have hp : MemLp (annulus.indicator ψ) 4 volume :=
    (memLp_indicator_iff_restrict measurable_annulus.nullMeasurableSet).mpr
      (hs.memLp.mono_exponent (by norm_num))
  have he : tilde ζ u ψ = ζ • u - annulus.indicator ψ • Geometry.streamVelocity ζ := by
    funext x
    by_cases hx : x ∈ annulus
    · simp [tilde, indicator_of_mem hx]
    have hh : x ∉ tsupport (Geometry.streamVelocity ζ) :=
      fun ha => hx (band_subset (hz.rot_support ha))
    simp [tilde, image_eq_zero_of_notMem_tsupport hh]
  rw [he]
  exact (hz.bounded.smul hu).sub (hp.smul hz.rot_bounded)

end Finn.Vorticity
