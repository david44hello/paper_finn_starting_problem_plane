-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CapacityStream

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.Capacity

open Finn.Geometry Real

/-! A concrete smooth mask on the annulus. Use the squared radius as radial
coordinate so that the differential of the inner polynomial is explicit. -/

namespace LogMask

def q (y : Plane) : ℝ := y.1 ^ 2 + y.2 ^ 2

def arg (L x : ℝ) : ℝ := 2 + log x / L

def step (L x : ℝ) : ℝ := if x = 0 then 0 else smoothTransition (arg L x)

def cutoff (a : ℝ) : Plane → ℝ := step (log (1 / a)) ∘ q

variable {x a L A : ℝ} {y : Plane}

theorem q_eq (y : Plane) : q y = radius y ^ 2 :=
  (Real.sq_sqrt (by positivity : 0 ≤ y.1 ^ 2 + y.2 ^ 2)).symm

theorem q_pos (hy : 0 < radius y) : 0 < q y := by rw [q_eq]; positivity

theorem smooth_q : ContDiff ℝ ∞ q := by unfold q; fun_prop

private theorem arg_le_zero (hL : 0 < log (1 / a))
    (hx : 0 < x) (h : x ≤ a ^ 2) : arg (log (1 / a)) x ≤ 0 := by
  have hb := log_le_log hx h
  rw [log_pow, Nat.cast_ofNat] at hb
  unfold arg
  rw [← le_sub_iff_add_le', div_le_iff₀ hL, one_div, log_inv]
  linarith

private theorem one_le_arg (ha : 0 < a) (hL : 0 < log (1 / a))
    (h : a ≤ x) : 1 ≤ arg (log (1 / a)) x := by
  have hb := log_le_log ha h
  unfold arg
  rw [← sub_le_iff_le_add', le_div_iff₀ hL, one_div, log_inv]
  linarith

theorem arg_mem (ha : 0 < a) (hL : 0 < log (1 / a))
    (hi : a ≤ radius y) (ho : radius y ≤ Real.sqrt a) :
    arg (log (1 / a)) (q y) ∈ Icc 0 1 := by
  have hr := ha.trans_le hi
  have hq : q y ≤ a := by
    rw [q_eq]
    exact (pow_le_pow_left₀ hr.le ho 2).trans_eq (Real.sq_sqrt ha.le)
  have hb := log_le_log (pow_pos ha 2) (show a ^ 2 ≤ q y by
    rw [q_eq]
    exact pow_le_pow_left₀ ha.le hi 2)
  have ht := log_le_log (q_pos hr) hq
  rw [log_pow, Nat.cast_ofNat] at hb
  unfold arg
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ hL, one_div, log_inv]
    linarith
  · rw [← le_sub_iff_add_le', div_le_iff₀ hL, one_div, log_inv]
    linarith

theorem inner (hL : 0 < log (1 / a)) (hy : y ∈ disk a) :
    cutoff a y = 0 := by
  change radius y < a at hy
  have h : q y ≤ a ^ 2 := by
    rw [q_eq]
    exact pow_le_pow_left₀ (sqrt_nonneg _) hy.le 2
  unfold cutoff step
  simp only [Function.comp_apply]
  split
  · rfl
  · next hz =>
    have hp := lt_of_le_of_ne (show 0 ≤ q y from by unfold q; positivity) (Ne.symm hz)
    exact smoothTransition.zero_of_nonpos (arg_le_zero hL hp h)

theorem outer (ha : 0 < a) (hL : 0 < log (1 / a)) (hy : Real.sqrt a ≤ radius y) :
    cutoff a y = 1 := by
  have h : a ≤ q y := by
    rw [q_eq]
    exact (Real.sq_sqrt ha.le).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) hy 2)
  simp only [cutoff, Function.comp_apply, step, ite_eq_right (ha.trans_le h).ne']
  exact smoothTransition.one_of_one_le (one_le_arg ha hL h)

theorem values (a : ℝ) (y : Plane) : cutoff a y ∈ Icc 0 1 := by
  simp only [cutoff, Function.comp_apply, step]
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

private theorem step_eq (L : ℝ) (hx : 0 < x) :
    step L =ᶠ[𝓝 x] smoothTransition ∘ arg L := by
  filter_upwards [lt_mem_nhds hx] with z hz
  exact ite_eq_right (ne_of_gt hz)

theorem smooth (ha : 0 < a) (hL : 0 < log (1 / a)) :
    ContDiff ℝ ∞ (cutoff a) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases h : y ∈ disk a
  · have ho : IsOpen (disk a) := isOpen_lt (by unfold radius; fun_prop) continuous_const
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds h] with z hz
    exact inner hL hz
  · have hq := q_pos (ha.trans_le (le_of_not_gt h))
    have hs : ContDiffAt ℝ ∞ (step (log (1/a))) (q y) := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ (step_eq _ hq)
      apply smoothTransition.contDiffAt.comp
      unfold arg
      fun_prop (disch := exact hq.ne')
    exact hs.comp y smooth_q.contDiffAt

private theorem smooth_d : ContDiff ℝ ∞ (deriv smoothTransition) :=
  (contDiff_infty_iff_deriv.mp smoothTransition.contDiff).2

private theorem bounds_d :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv smoothTransition x‖ ≤ A ∧ ‖deriv (deriv smoothTransition) x‖ ≤ A := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    smooth_d.continuous.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.mp smooth_d).2.continuous.continuousOn
  exact ⟨max 1 (max B C), le_max_left .., fun x hx =>
    ⟨(hB x hx).trans ((le_max_left ..).trans (le_max_right ..)),
      (hC x hx).trans ((le_max_right ..).trans (le_max_right ..))⟩⟩

def slope (L x : ℝ) : ℝ := deriv smoothTransition (arg L x) * (x⁻¹ / L)

def curvature (L x : ℝ) : ℝ :=
  deriv (deriv smoothTransition) (arg L x) * (x⁻¹ / L) * (x⁻¹ / L) +
    deriv smoothTransition (arg L x) * (-(x ^ 2)⁻¹ / L)

private theorem d_arg (L : ℝ) (hx : 0 < x) :
    HasDerivAt (arg L) (x⁻¹ / L) x :=
  ((Real.hasDerivAt_log hx.ne').div_const L).const_add 2

theorem d_step (L : ℝ) (hx : 0 < x) : HasDerivAt (step L) (slope L x) x := by
  have hf : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact (((hf.differentiable (by simp) (arg L x)).hasDerivAt.comp x
    (d_arg L hx))).congr_of_eventuallyEq (step_eq L hx)

theorem d_slope (L : ℝ) (hx : 0 < x) : HasDerivAt (slope L) (curvature L x) x := by
  have hf := (smooth_d.differentiable (by simp) (arg L x)).hasDerivAt.comp x (d_arg L hx)
  exact hf.mul ((hasDerivAt_inv hx.ne').div_const L)

private theorem slope_le (hL : 1 ≤ L) (hx : 0 < x)
    (h : ‖deriv smoothTransition (arg L x)‖ ≤ A) :
    ‖slope L x‖ ≤ A * (x⁻¹ / L) := by
  have hL' := zero_lt_one.trans_le hL
  rw [slope, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ x⁻¹ / L)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem curvature_le (hL : 1 ≤ L) (hx : 0 < x)
    (h : ‖deriv smoothTransition (arg L x)‖ ≤ A)
    (h' : ‖deriv (deriv smoothTransition) (arg L x)‖ ≤ A) :
    ‖curvature L x‖ ≤ 2 * A * ((x ^ 2)⁻¹ / L) := by
  have hL' := zero_lt_one.trans_le hL
  have hA := (norm_nonneg _).trans h
  have hsq : (x⁻¹ / L) ^ 2 ≤ (x ^ 2)⁻¹ / L := by
    field_simp
    exact hL
  unfold curvature
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, norm_mul, neg_div, norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ x⁻¹ / L),
    Real.norm_of_nonneg (by positivity : 0 ≤ (x ^ 2)⁻¹ / L), mul_assoc, ← sq]
  refine (add_le_add (mul_le_mul h' hsq (sq_nonneg _) hA)
    (mul_le_mul_of_nonneg_right h (by positivity))).trans_eq ?_
  ring

private theorem dq (z v : Plane) :
    fderiv ℝ q z v = 2 * (z.1 * v.1 + z.2 * v.2) := by
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2)
  rw [hd.fderiv (f := q)]
  simp [two_smul]
  ring

private theorem velocity_q (z : Plane) :
    streamVelocity q z = !₂[2 * z.2, -(2 * z.1)] := by
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, dq, axis]

private theorem norm_velocity_q (z : Plane) : ‖streamVelocity q z‖ = 2 * radius z := by
  rw [velocity_q, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  rw [show (2 * z.2) ^ 2 + (-(2 * z.1)) ^ 2 = 2 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rfl

private theorem norm_dvelocity_q (i : Fin 2) (z : Plane) :
    ‖Dx i (streamVelocity q) z‖ = 2 := by
  have hc (j : Fin 2) : Dx i (streamVelocity q) z j =
      Dx i (fun w => streamVelocity q w j) z := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z
      (((smooth_streamVelocity smooth_q).differentiable (by simp)) z).hasFDerivAt
    exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (axis i)) h.fderiv).symm
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hc, hc]
  have hf : DifferentiableAt ℝ (fun z : Plane => z.1) z := differentiableAt_fst
  have hs : DifferentiableAt ℝ (fun z : Plane => z.2) z := differentiableAt_snd
  fin_cases i <;> norm_num [velocity_q, Dx, axis, fderiv_const_mul hf, fderiv_const_mul hs,
    fderiv_neg, fderiv_fst, fderiv_snd, Real.sqrt_eq_iff_mul_self_eq]

theorem velocity (a : ℝ) (hy : 0 < radius y) :
    streamVelocity (cutoff a) y = slope (log (1 / a)) (q y) • streamVelocity q y := by
  have h := (d_step (log (1/a)) (q_pos hy)).comp_hasFDerivAt y
    (smooth_q.differentiable (by simp) y).hasFDerivAt
  simp only [one_div, log_inv] at h
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, cutoff, h.fderiv]

theorem gradient (a : ℝ) (hy : 0 < radius y) (i : Fin 2) :
    Dx i (streamVelocity (cutoff a)) y =
      slope (log (1/a)) (q y) • Dx i (streamVelocity q) y +
      (curvature (log (1/a)) (q y) * Dx i q y) • streamVelocity q y := by
  have h := (d_slope (log (1/a)) (q_pos hy)).comp_hasFDerivAt y
    (smooth_q.differentiable (by simp) y).hasFDerivAt
  have hv := (smooth_streamVelocity smooth_q).differentiable (by simp) y
  have he : streamVelocity (cutoff a) =ᶠ[𝓝 y] (slope (log (1/a)) ∘ q) • streamVelocity q := by
    have hr : Continuous radius := by unfold radius; fun_prop
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    exact velocity a hz
  rw [Dx, he.fderiv_eq, fderiv_smul h.differentiableAt hv, h.fderiv]
  rfl

private theorem velocity_le (hL : 1 ≤ log (1 / a)) (hy : 0 < radius y)
    (h : ‖deriv smoothTransition (arg (log (1/a)) (q y))‖ ≤ A) :
    ‖streamVelocity (cutoff a) y‖ ≤ 10 * A * (radius y * log (1 / a))⁻¹ := by
  have hL' := zero_lt_one.trans_le hL
  have hA := (norm_nonneg _).trans h
  rw [velocity a hy, norm_smul]
  refine (mul_le_mul_of_nonneg_right (slope_le hL (q_pos hy) h) (norm_nonneg _)).trans ?_
  rw [norm_velocity_q, q_eq]
  field_simp
  linarith

private theorem gradient_le (hL : 1 ≤ log (1 / a)) (hy : 0 < radius y)
    (h : ‖deriv smoothTransition (arg (log (1/a)) (q y))‖ ≤ A)
    (h' : ‖deriv (deriv smoothTransition) (arg (log (1/a)) (q y))‖ ≤ A) (i : Fin 2) :
    radius y * ‖Dx i (streamVelocity (cutoff a)) y‖ ≤
      10 * A * (radius y * log (1 / a))⁻¹ := by
  have hL' := zero_lt_one.trans_le hL
  have hA := (norm_nonneg _).trans h
  have hcurv := curvature_le hL (q_pos hy) h h'
  have hDx := (norm_Dx_le q i y).trans_eq (norm_velocity_q y)
  rw [gradient a hy i]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) hy.le).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_velocity_q, norm_dvelocity_q]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (slope_le hL (q_pos hy) h) (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right (mul_le_mul hcurv hDx (norm_nonneg _)
      ((norm_nonneg _).trans hcurv)) (by positivity : 0 ≤ 2 * radius y))) hy.le).trans_eq ?_
  rw [q_eq]
  field_simp
  ring

/-- The width of the transition is half the logarithmic scale. The constant
depends only on the fixed smooth transition, through two derivatives on [0,1]. -/
theorem masks : Masks := by
  obtain ⟨A, hA, hb⟩ := bounds_d
  refine ⟨10 * A, by linarith, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))] with a ha hh
  have ha' : 0 < a := ha
  have hL : 1 ≤ log (1 / a) := by
    rw [one_div, log_inv]
    linarith
  have hp := zero_lt_one.trans_le hL
  refine ⟨cutoff a, smooth ha' hp, fun _ => inner hp, fun _ => outer ha' hp,
    values a, fun y hi ho => ?_, fun i y hi ho => ?_⟩
  · exact velocity_le hL (ha'.trans_le hi) (hb _ (arg_mem ha' hp hi ho)).1
  · obtain ⟨h, h'⟩ := hb _ (arg_mem ha' hp hi ho)
    exact gradient_le hL (ha'.trans_le hi) h h' i

end LogMask

/-- The free stream estimates alone now supply all the cutoff errors. -/
theorem cutoffs (hf : FreeStreams) : Cutoffs :=
  cutoffs_of_streams LogMask.masks hf

/-- Direct Lemma 3 with the logarithmic mask constructed explicitly. -/
theorem vanishingBody_of_streams {K : Set Plane} {T : Evolution}
    (hK : Body K) (hw : Window K T) (hd : Adjoint.Diagonal K T)
    (hm : SmallMass) (hf : FreeStreams) (he : ExteriorEnergy K T) : VanishingBody K T :=
  vanishingBody hK hw hd hm (cutoffs hf) he

end Finn.Capacity
