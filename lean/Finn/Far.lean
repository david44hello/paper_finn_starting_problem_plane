-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution
public import Finn.Kernels

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Far

/-! ## Lemma 5, estimates after the whole-plane representation -/

/-- The separated part of a source supported in the disk of radius two. -/
def annularKernel (j : ℕ) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ τ in Ioi (0 : ℝ), ⨆ z ∈ {z : Plane | radius z ≤ 2 ∧ 1/2 ≤ radius (y-z)},
    ENNReal.ofReal ((bracket (y-z) τ ^ (2+j))⁻¹)

/-- The forcing outside the disk, with its spatial weight from the Z norm. -/
def outerKernel (y : Plane) : ℝ≥0∞ :=
  ∫⁻ z in far, (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((bracket (y-z) τ ^ 3)⁻¹)) *
    ENNReal.ofReal ((wake z ^ 2)⁻¹)

/-- Time profile after applying Hölder to the forcing within distance 1/2. -/
def localMass : ℝ≥0∞ :=
  ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (min (τ ^ (-5/6 : ℝ)) (τ ^ (-3/2 : ℝ)))

def localKernel (y : Plane) : ℝ≥0∞ :=
  if radius y ≤ 5/2 then localMass else 0

def majorant (C : ℝ) (M Z : ℝ≥0∞) (y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal C * M *
    (ENNReal.ofReal ((radius y ^ 2)⁻¹) + annularKernel 0 y + annularKernel 1 y) +
  ENNReal.ofReal C * Z * (outerKernel y + localKernel y)

/-- Open analytical step of Lemma 5. The cutoff, mean correction, whole-plane
representation, passage to the initial time and source estimates must give
this a.e. inequality, uniformly in the solution and time. In order the terms
are V₀, the two orders of the annular sources (the second also includes the
separated forcing in B₂), the forcing outside B₂ and the remaining forcing
in B₂ within distance 1/2. The constant includes the shift comparison. -/
def Majorization (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Trajectory, P.Solution K T E → ∀ t ∈ P.I,
    let M := P.annulus t + P.Z K
    ∀ᵐ y ∂dx far, ‖P.v t y‖ₑ ≤ majorant C M (P.Z K) y

/-- The two powers contribute at most 6 and 2 on either side of time one. -/
theorem localMass_le : localMass ≤ 8 := by
  have h₀ : -1 < (-5/6 : ℝ) := by norm_num
  have h₁ : (-3/2 : ℝ) < -1 := by norm_num
  have hsmall : (∫⁻ τ in Ioc (0 : ℝ) 1, ENNReal.ofReal (τ ^ (-5/6 : ℝ))) = 6 := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) h₀).1
    have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun τ => τ ^ (-5/6 : ℝ) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun _ hτ => Real.rpow_nonneg hτ.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl h₀),
      Real.one_rpow, Real.zero_rpow (by norm_num)]
    norm_num
  have hlarge : (∫⁻ τ in Ioi (1 : ℝ), ENNReal.ofReal (τ ^ (-3/2 : ℝ))) = 2 := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun τ => τ ^ (-3/2 : ℝ) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun _ hτ =>
        Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hτ).le) _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt h₁ zero_lt_one) hn, integral_Ioi_rpow_of_lt h₁ zero_lt_one,
      Real.one_rpow]
    norm_num
  rw [localMass, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    show (8 : ℝ≥0∞) = 6 + 2 by norm_num, ← hsmall, ← hlarge]
  exact add_le_add (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))

/-- The small-radius estimate of Lemma 4(1) requires a nonzero displacement. -/
theorem timeKernel_le_kappa {w : Plane} (hw : w ≠ 0) :
    (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((bracket w τ ^ 3)⁻¹)) ≤
      ENNReal.ofReal (128 * kappa w) := by
  unfold kappa
  split_ifs with h
  · exact lemma4.1 1 le_rfl w h
  have hr : 0 < radius w := by
    apply Real.sqrt_pos.mpr
    by_cases hx : w.1 = 0
    · have hy : w.2 ≠ 0 := fun hy => hw (Prod.ext hx hy)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  exact (lemma4.2.1 w hr (by linarith)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

/-- The diagonal is null in z. No pointwise bound for the time integral at
zero displacement is needed. Lemma 4(3) then controls the spatial integral. -/
theorem outerKernel_le {y : Plane} (hy : 2 ≤ radius y) :
    outerKernel y ≤ ENNReal.ofReal 128 * ENNReal.ofReal (1536 / wake y) := by
  refine le_trans ?_ (mul_le_mul_right (lemma4.2.2.2 y hy) (ENNReal.ofReal 128))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne y)] with z hz
  refine (mul_le_mul_left (timeKernel_le_kappa (sub_ne_zero.mpr hz.symm)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128), mul_assoc,
    ENNReal.ofReal_mul' (by positivity : 0 ≤ (wake z ^ 2)⁻¹)]

/-! ## Absorbing the wake weight -/

theorem one_le_wake {y : Plane} (hy : 2 ≤ radius y) : 1 ≤ wake y := by
  have hc : 1 ≤ |y.1| ∨ 1 ≤ |y.2| := by
    by_contra! h
    refine hy.not_gt ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr ?_)
    linarith [sq_le (abs_nonneg y.1) h.1.le, sq_le (abs_nonneg y.2) h.2.le,
      sq_abs y.1, sq_abs y.2]
  rcases hc with h | h
  · exact (Real.one_le_sqrt.mpr h).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact h.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

theorem wake_le_twice_radius {y : Plane} (hy : 2 ≤ radius y) :
    wake y ≤ 2 * radius y := by
  have hx : |y.1| ≤ radius y := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hz : |y.2| ≤ radius y := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [wake, two_mul]
  exact add_le_add ((Real.sqrt_le_left (by linarith)).mpr (hx.trans (by nlinarith))) hz

theorem weighted_radial_le {y : Plane} (hy : 2 ≤ radius y) :
    ENNReal.ofReal (wake y) * ENNReal.ofReal ((radius y ^ 2)⁻¹) ≤ 1 := by
  rw [← ENNReal.ofReal_mul (zero_le_one.trans (one_le_wake hy)), ENNReal.ofReal_le_one]
  exact mul_inv_le_one_of_le₀ ((wake_le_twice_radius hy).trans (by nlinarith)) (sq_nonneg _)

theorem weighted_annularKernel_le {j : ℕ} (hj : j ≤ 1) {y : Plane} (hy : 2 ≤ radius y) :
    ENNReal.ofReal (wake y) * annularKernel j y ≤ 5488 := by
  have hw := one_le_wake hy
  refine (mul_le_mul_right (lemma4.2.2.1 j hj y hy) _).trans ?_
  rw [← ENNReal.ofReal_mul (zero_le_one.trans hw), mul_left_comm,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5488), ENNReal.ofReal_ofNat]
  exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
    (mul_inv_le_one_of_le₀ (le_self_pow₀ hw (by omega)) (pow_nonneg (zero_le_one.trans hw) _)))

theorem weighted_outerKernel_le {y : Plane} (hy : 2 ≤ radius y) :
    ENNReal.ofReal (wake y) * outerKernel y ≤ 196608 := by
  have hw := zero_lt_one.trans_le (one_le_wake hy)
  refine (mul_le_mul_right (outerKernel_le hy) _).trans ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul hw.le, mul_div_cancel₀ _ hw.ne']
  norm_num

theorem weighted_localKernel_le {y : Plane} (hy : 2 ≤ radius y) :
    ENNReal.ofReal (wake y) * localKernel y ≤ 40 := by
  unfold localKernel
  split_ifs with h
  · have hw : wake y ≤ 5 := by linarith [wake_le_twice_radius hy]
    exact (mul_le_mul (ENNReal.ofReal_le_ofReal hw) localMass_le (by positivity)
      (by positivity)).trans (by norm_num)
  · simp

/-- Uniform weighted estimate for the five contributions. This also works
when the annulus supremum is infinite. -/
theorem weighted_majorant_le (C : ℝ) {M Z : ℝ≥0∞} (hZ : Z ≤ M) {y : Plane}
    (hy : 2 ≤ radius y) :
    ENNReal.ofReal (wake y) * majorant C M Z y ≤ ENNReal.ofReal (207625 * C) * M := by
  have hA : ENNReal.ofReal (wake y) *
      (ENNReal.ofReal ((radius y ^ 2)⁻¹) + annularKernel 0 y + annularKernel 1 y) ≤ 10977 := by
    rw [mul_add, mul_add]
    exact (add_le_add (add_le_add (weighted_radial_le hy)
      (weighted_annularKernel_le (j := 0) (by decide) hy))
      (weighted_annularKernel_le (j := 1) le_rfl hy)).trans (by norm_num)
  have hF : ENNReal.ofReal (wake y) * (outerKernel y + localKernel y) ≤ 196648 := by
    rw [mul_add]
    exact (add_le_add (weighted_outerKernel_le hy) (weighted_localKernel_le hy)).trans
      (by norm_num)
  rw [majorant, mul_add, mul_left_comm, mul_left_comm (ENNReal.ofReal (wake y))]
  refine (add_le_add (mul_le_mul_right hA (ENNReal.ofReal C * M))
    (mul_le_mul (mul_le_mul_right hZ (ENNReal.ofReal C)) hF (by positivity)
      (by positivity))).trans_eq ?_
  rw [← mul_add, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 207625),
    mul_assoc (ENNReal.ofReal 207625), mul_comm (ENNReal.ofReal C * M)]
  norm_num

/-! ## From a.e. majorization to the spatial norm -/

variable {K : Set Plane} {T : Evolution} {E : Field} {P : Trajectory} {t : ℝ}

theorem far_subset_exterior (hK : Body K) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1/4)) :
    far ⊆ exterior K a := by
  rintro y (hy : 2 ≤ radius y) ⟨x, hx, rfl⟩
  have hr : radius (a • x) = a * radius x := by
    change Real.sqrt ((a * x.1) ^ 2 + (a * x.2) ^ 2) = a * radius x
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.1.le]
    rfl
  have hx' : radius x < 1 := hK.2.1 hx
  rw [hr] at hy
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1/4)
    (hy.trans ((mul_le_of_le_one_right ha.1.le hx'.le).trans ha.2))

/-- The uniform L⁴ hypothesis gives measurability at every time in the
interval, including times outside any exceptional set for joint measurability. -/
theorem measurable_slice (hP : P.Solution K T E) (ht : t ∈ P.I) :
    AEStronglyMeasurable (P.v t) (dx (exterior K P.a)) :=
  aestronglyMeasurable_of_eLpNorm_lt_top
    ((le_biSup (fun s => eLpNorm (P.v s) 4 (dx (exterior K P.a))) ht).trans_lt
      hP.2.2.2.2.2.2.1)

theorem outer_le (hK : Body K) (hP : P.Solution K T E) (ht : t ∈ P.I) {C : ℝ}
    (h : ∀ᵐ y ∂dx far, ‖P.v t y‖ₑ ≤ majorant C (P.annulus t + P.Z K) (P.Z K) y) :
    P.outer t ≤ ENNReal.ofReal (207625 * C) * (P.annulus t + P.Z K) := by
  have hm : AEStronglyMeasurable (P.v t) (dx far) :=
    (measurable_slice hP ht).mono_measure
      (Measure.restrict_mono_set volume (far_subset_exterior hK hP.1))
  have hw : Measurable wake := by unfold wake; fun_prop
  have hmul : AEStronglyMeasurable (fun y => wake y * ‖P.v t y‖) (dx far) :=
    hw.aestronglyMeasurable.mul hm.norm
  have hf : MeasurableSet far := by
    unfold far radius
    exact measurableSet_le measurable_const (by fun_prop)
  rw [Trajectory.outer, eLpNorm_exponent_top hmul]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [h, ae_restrict_mem hf] with y hv hy
  have hn := zero_le_one.trans (one_le_wake hy)
  rw [Real.eNorm_of_nonneg (mul_nonneg hn (norm_nonneg _)), ENNReal.ofReal_mul hn, ofReal_norm]
  exact (mul_le_mul_right hv _).trans (weighted_majorant_le C le_add_self hy)

theorem sizeX_eq (hP : P.Solution K T E) (ht : t ∈ P.I) :
    sizeX (exterior K P.a) (P.v t) = P.localSix K t + P.outer t := by
  have hm := (measurable_slice hP ht).mono_measure
    (Measure.restrict_mono_set volume (show near (exterior K P.a) ⊆ exterior K P.a from
      inter_subset_left))
  unfold sizeX xSlice
  rw [eLpNorm_norm _ hm]
  rfl

/-- A single uniform constant gives the outer and full spatial estimates. -/
theorem Majorization.estimates (h : Majorization K T E) (hK : Body K) :
    ∃ D : ℝ, 0 < D ∧ ∀ P : Trajectory, P.Solution K T E → ∀ t ∈ P.I,
      P.outer t ≤ ENNReal.ofReal D * (P.annulus t + P.Z K) ∧
      sizeX (exterior K P.a) (P.v t) ≤ P.localSix K t +
        ENNReal.ofReal D * (P.annulus t + P.Z K) := by
  obtain ⟨C, hC, hmaj⟩ := h
  refine ⟨207625 * C, by positivity, ?_⟩
  intro P hP t ht
  have ho := outer_le hK hP ht (hmaj P hP t ht)
  rw [sizeX_eq hP ht]
  exact ⟨ho, add_le_add le_rfl ho⟩

end Finn.Far

namespace Finn

/-- Lemma 5 conditional only on the pointwise representation estimates
for the given body, evolution and lift. -/
theorem lemma5 {K : Set Plane} {T : Evolution} {E : Field}
    (hK : Body K) (hmaj : Far.Majorization K T E) : FarEstimate K T E := by
  obtain ⟨D, hD, h⟩ := hmaj.estimates hK
  exact ⟨D, hD, fun P hP t ht => (h P hP t ht).1⟩

end Finn
