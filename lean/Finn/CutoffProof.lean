-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Cutoff

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Finn.Cutoff

/-! Use the squared Euclidean radius as the scalar variable. In this variable the
annulus is `[a², a]`, and its logarithmic width is exactly `log (1 / a)`. -/

/-- Squared Euclidean radius in product coordinates. -/
def sqRadius (y : Plane) : ℝ := y.1 ^ 2 + y.2 ^ 2

/-- Normalized logarithmic position of the squared radius in the annulus. -/
def logParam (a s : ℝ) : ℝ :=
  (Real.log s - Real.log (a ^ 2)) / Real.log (1 / a)

/-- Smooth step in the squared-radius variable away from the origin. -/
def radialStep (a : ℝ) := Real.smoothTransition ∘ logParam a

/-- The smoothed logarithmic cutoff of Lemma 3, extended by zero at the origin. -/
def logarithmic (a : ℝ) (y : Plane) : ℝ :=
  if 0 < sqRadius y then radialStep a (sqRadius y) else 0

variable {a s : ℝ} {y : Plane}

private theorem q_eq (y : Plane) : sqRadius y = radius y ^ 2 :=
  (Real.sq_sqrt (show 0 ≤ sqRadius y by unfold sqRadius; positivity)).symm

private theorem smooth_q : ContDiff ℝ ∞ sqRadius := by unfold sqRadius; fun_prop

private theorem continuous_radius : Continuous radius := by unfold radius; fun_prop

private theorem q_pos (hy : 0 < radius y) : 0 < sqRadius y := by
  rw [q_eq]
  exact sq_pos_of_pos hy

private theorem log_width (a : ℝ) :
    Real.log (1 / a) = Real.log a - Real.log (a ^ 2) := by
  rw [one_div, Real.log_inv, Real.log_pow]
  norm_num
  ring

private theorem logParam_mem (ha : 0 < a) (hL : 0 < Real.log (1 / a))
    (h₁ : a ≤ radius y) (h₂ : radius y ≤ Real.sqrt a) :
    logParam a (sqRadius y) ∈ Icc (0 : ℝ) 1 := by
  have hq₁ : a ^ 2 ≤ sqRadius y := (pow_le_pow_left₀ ha.le h₁ 2).trans_eq (q_eq y).symm
  have hq₂ : sqRadius y ≤ a := (q_eq y).trans_le (Real.le_sqrt (ha.trans_le h₁).le ha.le |>.mp h₂)
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (sq_pos_of_pos ha) hq₁)) hL.le
  · rw [logParam, div_le_iff₀ hL, one_mul, log_width]
    exact sub_le_sub (Real.log_le_log (q_pos (ha.trans_le h₁)) hq₂) le_rfl

private theorem inner_value (hL : 0 < Real.log (1 / a)) (hy : radius y ≤ a) :
    logarithmic a y = 0 := by
  unfold logarithmic
  split
  · rename_i hq
    have h : sqRadius y ≤ a ^ 2 := (q_eq y).trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2)
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log hq h)) hL.le)
  · rfl

private theorem outer_value (ha : 0 < a) (hL : 0 < Real.log (1 / a))
    (hy : Real.sqrt a ≤ radius y) : logarithmic a y = 1 := by
  have hq : a ≤ sqRadius y := (Real.sqrt_le_iff.mp hy).2.trans_eq (q_eq y).symm
  rw [logarithmic, ite_eq_left (ha.trans_le hq), radialStep, Function.comp_apply]
  apply Real.smoothTransition.one_of_one_le
  rw [logParam, one_le_div hL, log_width]
  exact sub_le_sub (Real.log_le_log ha hq) le_rfl

private theorem near_positive (a : ℝ) (hy : 0 < sqRadius y) :
    logarithmic a =ᶠ[𝓝 y] radialStep a ∘ sqRadius := by
  filter_upwards [smooth_q.continuous.continuousAt.eventually (lt_mem_nhds hy)] with z hz
  exact ite_eq_left hz

private theorem near_inner (hL : 0 < Real.log (1 / a)) (hy : radius y < a) :
    logarithmic a =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hy)] with z hz
  exact inner_value hL (le_of_lt hz)

private theorem smooth_logarithmic (ha : 0 < a) (hL : 0 < Real.log (1 / a)) :
    ContDiff ℝ ∞ (logarithmic a) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge (radius y) a with hy | hy
  · exact contDiffAt_const.congr_of_eventuallyEq (near_inner hL hy)
  have hq := q_pos (ha.trans_le hy)
  have hp : ContDiffAt ℝ ∞ (logParam a) (sqRadius y) := by
    unfold logParam
    exact ((contDiffAt_id.log hq.ne').sub contDiffAt_const).div_const _
  exact ((Real.smoothTransition.contDiffAt.comp _ hp).comp y
    smooth_q.contDiffAt).congr_of_eventuallyEq (near_positive a hq)

private theorem off_annulus (ha : 0 < a) (hL : 0 < Real.log (1 / a))
    (hy : ¬ (a ≤ radius y ∧ radius y ≤ Real.sqrt a)) :
    ∃ b : ℝ, logarithmic a =ᶠ[𝓝 y] fun _ => b := by
  rcases lt_or_ge (radius y) a with h | h
  · exact ⟨0, near_inner hL h⟩
  have ho : Real.sqrt a < radius y := lt_of_not_ge fun h' => hy ⟨h, h'⟩
  refine ⟨1, ?_⟩
  filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds ho)] with z hz
  exact outer_value ha hL (le_of_lt hz)

private theorem Dx_congr {f g : Plane → ℝ} (h : f =ᶠ[𝓝 y] g) (i : Fin 2) :
    Dx i f =ᶠ[𝓝 y] Dx i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L (axis i)) hz

private theorem partials_zero {f : Plane → ℝ} {b : ℝ} (h : f =ᶠ[𝓝 y] fun _ => b)
    (i j : Fin 2) : Dx i f y = 0 ∧ Dx i (Dx j f) y = 0 := by
  have hz : Dx j f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [Dx_congr h j] with z hz
    rw [hz]
    simp [Dx]
  simp [Dx, h.fderiv_eq, hz.fderiv_eq]

/-! ### Scalar derivatives with respect to squared radius -/

open Real (smoothTransition)

private theorem smooth_step : ContDiff ℝ ∞ smoothTransition :=
  Real.smoothTransition.contDiff

private theorem smooth_step_deriv : ContDiff ℝ ∞ (deriv smoothTransition) :=
  (contDiff_infty_iff_deriv.mp smooth_step).2

private def StepBound (M : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, |deriv smoothTransition t| ≤ M ∧
    |deriv (deriv smoothTransition) t| ≤ M

private theorem step_bound : ∃ M : ℝ, 0 ≤ M ∧ StepBound M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    smooth_step_deriv.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smooth_step_deriv.continuous_deriv (by simp)).continuousOn
  refine ⟨max B D, le_trans (norm_nonneg _) ((hB 0 (left_mem_Icc.mpr zero_le_one)).trans
    (le_max_left _ _)), fun t ht => ?_⟩
  simpa only [Real.norm_eq_abs] using
    And.intro ((hB t ht).trans (le_max_left B D)) ((hD t ht).trans (le_max_right B D))

private def slope (a s : ℝ) : ℝ :=
  deriv smoothTransition (logParam a s) / (s * Real.log (1 / a))

private def slopeDeriv (a s : ℝ) : ℝ :=
  (deriv (deriv smoothTransition) (logParam a s) / Real.log (1 / a) -
    deriv smoothTransition (logParam a s)) / (s ^ 2 * Real.log (1 / a))

private theorem hasDeriv_logParam (a : ℝ) (hs : 0 < s) :
    HasDerivAt (logParam a) (s⁻¹ / Real.log (1 / a)) s :=
  ((Real.hasDerivAt_log hs.ne').sub_const _).div_const _

private theorem hasDeriv_radialStep (a : ℝ) (hs : 0 < s) :
    HasDerivAt (radialStep a) (slope a s) s := by
  have h := ((smooth_step.differentiable (by simp)) (logParam a s)).hasDerivAt
  apply (h.comp s (hasDeriv_logParam a hs)).congr_deriv
  simp only [slope, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem hasDeriv_slope (hL : 0 < Real.log (1 / a)) (hs : 0 < s) :
    HasDerivAt (slope a) (slopeDeriv a s) s := by
  have h := ((smooth_step_deriv.differentiable (by simp)) (logParam a s)).hasDerivAt
  have hd := (h.comp s (hasDeriv_logParam a hs)).fun_div
    ((hasDerivAt_id' s).mul_const (Real.log (1 / a))) (mul_pos hs hL).ne'
  apply hd.congr_deriv
  simp only [slopeDeriv, Function.comp_apply, one_mul]
  field_simp

variable {M : ℝ}

private theorem scalar_bounds (hb : StepBound M) (hL : 1 ≤ Real.log (1 / a))
    (hs : 0 < s) (ht : logParam a s ∈ Icc (0 : ℝ) 1) :
    |slope a s| ≤ M / (s * Real.log (1 / a)) ∧
    |slopeDeriv a s| ≤ 2 * M / (s ^ 2 * Real.log (1 / a)) := by
  obtain ⟨h₁, h₂⟩ := hb _ ht
  have hpos := zero_lt_one.trans_le hL
  constructor
  · rw [slope, abs_div, abs_of_pos (mul_pos hs hpos)]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  · rw [slopeDeriv, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hs) hpos)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos hpos, two_mul]
    exact add_le_add ((div_le_self (abs_nonneg _) hL).trans h₂) h₁

/-! ### Partial derivatives on the plane -/

private theorem Dx_sqRadius (i : Fin 2) :
    Dx i sqRadius = if i = 0 then (fun y : Plane => 2 * y.1) else (fun y => 2 * y.2) := by
  funext y
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).pow 2)
  change fderiv ℝ ((fun z : Plane => z.1 ^ 2) + fun z => z.2 ^ 2) y (axis i) = _
  rw [h.fderiv]
  by_cases hi : i = 0 <;> simp [axis, hi, two_smul, two_mul]

private theorem Dx_sqRadius_bound (i : Fin 2) (y : Plane) :
    |Dx i sqRadius y| ≤ 2 * radius y := by
  rw [Dx_sqRadius]
  split
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg y.2)))
      (by norm_num)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg y.1)))
      (by norm_num)

private theorem Dx_Dx_sqRadius_bound (i j : Fin 2) (y : Plane) :
    |Dx i (Dx j sqRadius) y| ≤ 2 := by
  rw [Dx_sqRadius]
  have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).const_mul (2 : ℝ)).fderiv
  have h₂ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).const_mul (2 : ℝ)).fderiv
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    norm_num [hi, hj, Dx, axis, h₁, h₂]

private theorem first_formula (a : ℝ) (i : Fin 2) (hy : 0 < sqRadius y) :
    Dx i (logarithmic a) y = slope a (sqRadius y) * Dx i sqRadius y := by
  have h := (hasDeriv_radialStep a hy).comp_hasFDerivAt y
    ((smooth_q.differentiable (by simp)) y).hasFDerivAt
  rw [Dx, (near_positive a hy).fderiv_eq, h.fderiv]
  rfl

private theorem second_formula (hL : 0 < Real.log (1 / a)) (i j : Fin 2) (hy : 0 < sqRadius y) :
    Dx i (Dx j (logarithmic a)) y =
      slope a (sqRadius y) * Dx i (Dx j sqRadius) y +
      Dx j sqRadius y * (slopeDeriv a (sqRadius y) * Dx i sqRadius y) := by
  have heq : Dx j (logarithmic a) =ᶠ[𝓝 y] (slope a ∘ sqRadius) * Dx j sqRadius := by
    filter_upwards [smooth_q.continuous.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    exact first_formula a j hz
  have h := (hasDeriv_slope hL hy).comp_hasFDerivAt y
    ((smooth_q.differentiable (by simp)) y).hasFDerivAt
  have hd : DifferentiableAt ℝ (Dx j sqRadius) y := by
    rw [Dx_sqRadius]
    split <;> fun_prop
  rw [Dx, heq.fderiv_eq, (h.mul hd.hasFDerivAt).fderiv]
  rfl

private theorem annulus_estimates (hM : 0 ≤ M) (hb : StepBound M) (ha : 0 < a)
    (hL : 1 ≤ Real.log (1 / a)) (h₁ : a ≤ radius y) (h₂ : radius y ≤ Real.sqrt a) :
    (∀ i, |Dx i (logarithmic a) y| ≤ 10 * M / (radius y * Real.log (1 / a))) ∧
    (∀ i j, |Dx i (Dx j (logarithmic a)) y| ≤ 10 * M / (radius y ^ 2 * Real.log (1 / a))) := by
  have hr := ha.trans_le h₁
  have hq := q_pos hr
  have hp := zero_lt_one.trans_le hL
  obtain ⟨hs, hd⟩ := scalar_bounds hb hL hq (logParam_mem ha hp h₁ h₂)
  constructor
  · intro i
    rw [first_formula a i hq, abs_mul]
    calc
      _ ≤ M / (sqRadius y * Real.log (1 / a)) * (2 * radius y) :=
        mul_le_mul hs (Dx_sqRadius_bound i y) (abs_nonneg _) (by positivity)
      _ = 2 * M / (radius y * Real.log (1 / a)) := by rw [q_eq]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro i j
    rw [second_formula hp i j hq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ M / (sqRadius y * Real.log (1 / a)) * 2 +
          2 * radius y * (2 * M / (sqRadius y ^ 2 * Real.log (1 / a)) * (2 * radius y)) := by
        exact add_le_add
          (mul_le_mul hs (Dx_Dx_sqRadius_bound i j y) (abs_nonneg _) (by positivity))
          (mul_le_mul (Dx_sqRadius_bound j y)
            (mul_le_mul hd (Dx_sqRadius_bound i y) (abs_nonneg _) (by positivity))
            (by positivity) (by positivity))
      _ = _ := by
        rw [q_eq]
        field_simp
        ring

/-- One constant works for the explicit cutoff at every positive radius with
logarithmic width at least one. -/
theorem good_logarithmic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → 1 ≤ Real.log (1 / a) → Good a C (logarithmic a) := by
  obtain ⟨M, hM, hb⟩ := step_bound
  refine ⟨10 * M, by positivity, fun a ha hL => ?_⟩
  have hp := zero_lt_one.trans_le hL
  refine {
    smooth := smooth_logarithmic ha hp
    inner_le := fun _ hy => inner_value hp hy
    outer := fun _ hy => outer_value ha hp hy
    range := ?_
    first := fun i _ h₁ h₂ => (annulus_estimates hM hb ha hL h₁ h₂).1 i
    second := fun i j _ h₁ h₂ => (annulus_estimates hM hb ha hL h₁ h₂).2 i j
    first_zero := ?_
    second_zero := ?_ }
  · intro y
    unfold logarithmic
    split
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact left_mem_Icc.mpr zero_le_one
  · intro i y hy
    obtain ⟨b, h⟩ := off_annulus ha hp hy
    exact (partials_zero h i i).1
  · intro i j y hy
    obtain ⟨b, h⟩ := off_annulus ha hp hy
    exact (partials_zero h i j).2

/-- Smooth planar cutoffs with a single constant for all sufficiently small
positive radii. -/
theorem exists_good : ExistsGood := by
  obtain ⟨C, hC, h⟩ := good_logarithmic
  refine ⟨C, hC, ?_⟩
  have hL : Tendsto (fun a : ℝ => Real.log (1 / a)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, hL.eventually (eventually_ge_atTop 1)] with a ha hLa
  exact ⟨logarithmic a, h a ha hLa⟩

end Finn.Cutoff
