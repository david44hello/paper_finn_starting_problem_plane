-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HeatPairTime
public import Finn.HeatPairGaussian

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.HeatPair

open Vorticity FreeLift Adjoint

variable {s t u r : ℝ} {h : Speed} {M R : ℝ → Scalar}

/-! Spatial cancellation.  The profile need not decay at infinity.
We use whole-plane integration by parts with integrable products. -/

private def coord (i : Fin 2) (x : Plane) : ℝ := if i = 0 then x.1 else x.2

private theorem line (hrt : r < t) (h : Speed) (x : Plane) (i : Fin 2) :
    let w := x - (displacement h t r, 0)
    HasDerivAt (fun a : ℝ => K h t r (x + a • axis i))
      (K h t r x * (-coord i w / (2 * (t-r)))) 0 := by
  let d := displacement h t r
  have hx := (((hasDerivAt_id' (0 : ℝ)).mul_const (axis i).1).const_add x.1).sub_const d
  have hy := ((hasDerivAt_id' (0 : ℝ)).mul_const (axis i).2).const_add x.2
  have hq : ∀ z : Plane, radius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
    fun _ => Real.sq_sqrt (by positivity)
  dsimp only
  simp only [K_eq, heatDensity, hq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sub_zero]
  convert ((((hx.pow 2).add (hy.pow 2)).neg.div_const (4 * (t-r))).exp.div_const
    (4 * Real.pi * (t-r))) using 1
  have ht := sub_pos.mpr hrt
  fin_cases i <;> simp [axis, coord, d] <;> field_simp <;> ring

private theorem first (hrt : r < t) (h : Speed) (i : Fin 2) :
    Dx i (K h t r) = fun x => K h t r x *
      (-coord i (x - (displacement h t r, 0)) / (2 * (t-r))) := by
  funext x
  have hf := ((smooth_kernel (t-r) (displacement (-h) t r) 0).differentiable
    (by simp) x).hasFDerivAt
  exact (hf.hasLineDerivAt (axis i)).unique (line hrt h x i)

private theorem second (hrt : r < t) (h : Speed) (x : Plane) (i : Fin 2) :
    Dx i (Dx i (K h t r)) x = K h t r x *
      (coord i (x - (displacement h t r, 0)) ^ 2 / (4 * (t-r)^2) - 1/(2 * (t-r))) := by
  have hc : HasDerivAt (fun a : ℝ => coord i (x + a • axis i - (displacement h t r, 0))) 1 0 := by
    fin_cases i
    · simpa [coord, axis] using
        (((hasDerivAt_id' (0 : ℝ)).const_add x.1).sub_const (displacement h t r))
    · simpa [coord, axis] using ((hasDerivAt_id' (0 : ℝ)).const_add x.2)
  have hm : ContDiff ℝ ∞ (Dx i (K h t r)) := smooth_Dx (smooth_kernel _ _ _) i
  have hf := ((hm.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (axis i))
  change HasDerivAt (fun a : ℝ => Dx i (K h t r) (x + a • axis i))
    (Dx i (Dx i (K h t r)) x) 0 at hf
  conv at hf => arg 1; simp only [first hrt h i]
  refine (hf.unique ((line hrt h x i).mul (hc.neg.div_const (2 * (t-r))))).trans ?_
  simp only [zero_smul, add_zero]
  have ht := sub_pos.mpr hrt
  field_simp
  ring

/-- A single coefficient for both first and second derivatives. -/
def coeff (τ : ℝ) : ℝ := (1 / (2 * τ) + 1 / (4 * τ^2)) * (2 + 16 * τ)

def wide (h : Speed) (t r : ℝ) (x : Plane) : ℝ :=
  coeff (t-r) * heatDensity (2*(t-r)) (x - (displacement h t r, 0))

private theorem polynomial {τ : ℝ} (hτ : 0 < τ) (x : Plane) (i : Fin 2) :
    |heatDensity τ x * (-coord i x / (2 * τ))| ≤
      coeff τ * heatDensity (2*τ) x ∧
    |heatDensity τ x * (coord i x ^ 2 / (4 * τ^2) - 1/(2 * τ))| ≤
      coeff τ * heatDensity (2*τ) x := by
  let q := (1 + (x.1^2 + x.2^2))
  have hq : 1 ≤ q := by unfold q; nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have hi : coord i x ^ 2 ≤ q := by
    unfold coord q
    split <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have ha : |coord i x| ≤ q := by
    have hsq : coord i x ^ 2 + 1 ≤ q := by
      unfold coord q
      split <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    nlinarith [sq_abs (coord i x), sq_nonneg (|coord i x| - 1)]
  have hd (a : ℝ) (hb : |a| ≤ q / (4 * τ^2) + q / (2 * τ)) :
      |heatDensity τ x * a| ≤ coeff τ * heatDensity (2*τ) x := by
    rw [abs_mul, abs_of_nonneg (heatDensity_nonneg hτ x)]
    refine (mul_le_mul_of_nonneg_left hb (heatDensity_nonneg hτ x)).trans ?_
    unfold coeff
    calc
      _ = (1 / (2 * τ) + 1 / (4 * τ^2)) * (heatDensity τ x * q) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (moment hτ x) (by positivity)
  constructor
  · apply hd
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * τ)]
    exact (div_le_div_of_nonneg_right ha (by positivity)).trans
      (le_add_of_nonneg_left (div_nonneg (by linarith) (by positivity)))
  · apply hd
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right hi (by positivity)
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right hq (by positivity)

theorem derivative_bounds (hrt : r < t) (h : Speed) (x : Plane) (i : Fin 2) :
    |Dx i (K h t r) x| ≤ wide h t r x ∧
    |Dx i (Dx i (K h t r)) x| ≤ wide h t r x := by
  rw [second hrt, first hrt]
  simp only [K_eq, wide]
  exact polynomial (sub_pos.mpr hrt) _ i

theorem int_K (hrt : r < t) (h : Speed) : Integrable (K h t r) := by
  simp only [show K h t r = fun x => heatDensity (t-r) (x - (displacement h t r, 0)) from
    funext (K_eq h t r)]
  exact int_density (sub_pos.mpr hrt) _

private theorem int_wide (hrt : r < t) (h : Speed) : Integrable (wide h t r) :=
  (int_density (mul_pos two_pos (sub_pos.mpr hrt)) (displacement h t r, 0)).const_mul _

private theorem int_dx (hrt : r < t) (h : Speed) (i : Fin 2) :
    Integrable (Dx i (K h t r)) := by
  have hs : ContDiff ℝ ∞ (K h t r) := smooth_kernel _ _ _
  refine (int_wide hrt h).mono' (smooth_Dx hs i).continuous.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (derivative_bounds hrt h x i).1

private theorem int_dxx (hrt : r < t) (h : Speed) (i : Fin 2) :
    Integrable (Dx i (Dx i (K h t r))) := by
  have hs : ContDiff ℝ ∞ (K h t r) := smooth_kernel _ _ _
  refine (int_wide hrt h).mono' (smooth_Dx (smooth_Dx hs i) i).continuous.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (derivative_bounds hrt h x i).2

theorem mul_int {f g : Scalar} {C : ℝ} (hf : Integrable f)
    (hg : ContDiff ℝ ∞ g) (hb : ∀ x, |g x| ≤ C) : Integrable (fun x => f x * g x) :=
  hf.mul_bdd hg.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))

private theorem parts {f g : Scalar} {C : ℝ} (i : Fin 2)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hi : Integrable f) (hd : Integrable (Dx i f))
    (hb : ∀ x, |g x| ≤ C) (hb' : ∀ x, |Dx i g x| ≤ C) :
    (∫ x, Dx i f x * g x) = -(∫ x, f x * Dx i g x) := by
  symm
  apply neg_eq_iff_eq_neg.mpr
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := g) (v := axis i)
    (mul_int hd hg hb) (mul_int hi (smooth_Dx hg i) hb') (mul_int hi hg hb)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)

theorem K'_backward (h : Speed) (hrt : r < t) (x : Plane) :
    K' h t r x = h r * Dx 0 (K h t r) x -
      (Dx 0 (Dx 0 (K h t r)) x + Dx 1 (Dx 1 (K h t r)) x) := by
  unfold K' K
  simpa only [Pi.neg_apply, neg_neg] using backward (-h) hrt 0 x

theorem K'_bound (h : Speed) (hh : |h r| ≤ 1) (hrt : r < t) (x : Plane) :
    |K' h t r x| ≤ 3 * wide h t r x := by
  rw [K'_backward h hrt]
  have h0 := derivative_bounds hrt h x 0
  have h1 := derivative_bounds hrt h x 1
  have hm : |h r * Dx 0 (K h t r) x| ≤ wide h t r x := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans h0.1
  refine (abs_sub _ _).trans ((add_le_add hm ((abs_add_le _ _).trans
    (add_le_add h0.2 h1.2))).trans_eq ?_)
  ring

theorem Data.int_K_M (D : Data s t h M R) (hsr : s ≤ r) (hrt : r < t) :
    Integrable (fun x => K h t r x * M r x) := by
  obtain ⟨C, hC⟩ := D.bound
  exact mul_int (int_K hrt h) (D.smooth r ⟨hsr, hrt.le⟩)
    (C := C) (fun x => (hC r ⟨hsr, hrt.le⟩ x).1)

private def flux (i : Fin 2) (f g : Scalar) : Scalar :=
  fun x => Dx i f x * g x + f x * Dx i g x

private theorem flux_zero {f g : Scalar} {C : ℝ} (i : Fin 2)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hi : Integrable f) (hd : Integrable (Dx i f))
    (hb : ∀ x, |g x| ≤ C) (hb' : ∀ x, |Dx i g x| ≤ C) :
    Integrable (flux i f g) ∧ (∫ x, flux i f g x) = 0 := by
  have ha := mul_int hd hg hb
  have hb₂ := mul_int hi (smooth_Dx hg i) hb'
  refine ⟨ha.add hb₂, ?_⟩
  unfold flux
  rw [integral_add ha hb₂, parts i hf hg hi hd hb hb', neg_add_cancel]

private def diffFlux (i : Fin 2) (f g : Scalar) : Scalar :=
  flux i f (Dx i g) - flux i (Dx i f) g

/-- At any earlier time where the forcing pairing is integrable, the
drift and diffusion in the time derivative cancel after integration. -/
theorem Data.space (D : Data s t h M R) (hsr : s ≤ r) (hrt : r < t)
    (hR : Integrable (fun x => K h t r x * R r x)) :
    (∫ x, K' h t r x * M r x + K h t r x * rhs h M R r x) =
      ∫ x, K h t r x * R r x := by
  obtain ⟨C, hC⟩ := D.bound
  have hm := D.smooth r ⟨hsr, hrt.le⟩
  have hb := hC r ⟨hsr, hrt.le⟩
  have hk : ContDiff ℝ ∞ (K h t r) := smooth_kernel _ _ _
  have h1 := flux_zero (C := C) 0 hk hm (int_K hrt h) (int_dx hrt h 0)
    (fun x => (hb x).1) (fun x => (hb x).2.1 0)
  have h2 (i : Fin 2) : Integrable (diffFlux i (K h t r) (M r)) ∧
      (∫ x, diffFlux i (K h t r) (M r) x) = 0 := by
    have ha := flux_zero (C := C) i hk (smooth_Dx hm i) (int_K hrt h) (int_dx hrt h i)
      (fun x => (hb x).2.1 i) (fun x => (hb x).2.2 i i)
    have hc := flux_zero (C := C) i (smooth_Dx hk i) hm (int_dx hrt h i) (int_dxx hrt h i)
      (fun x => (hb x).1) (fun x => (hb x).2.1 i)
    refine ⟨ha.1.sub hc.1, ?_⟩
    simp only [diffFlux, Pi.sub_apply, integral_sub ha.1 hc.1, ha.2, hc.2, sub_zero]
  have he (x : Plane) :
      K' h t r x * M r x + K h t r x * rhs h M R r x =
      h r * flux 0 (K h t r) (M r) x +
        (diffFlux 0 (K h t r) (M r) x + diffFlux 1 (K h t r) (M r) x) +
        K h t r x * R r x := by
    rw [K'_backward h hrt]
    simp only [rhs, Δs, Pi.add_apply, diffFlux, Pi.sub_apply, flux]
    ring
  have ia := h1.1.const_mul (h r)
  have ib := (h2 0).1.fun_add (h2 1).1
  simp_rw [he]
  rw [integral_add (ia.fun_add ib) hR, integral_add ia ib,
    integral_add (h2 0).1 (h2 1).1, integral_const_mul, h1.2, (h2 0).2, (h2 1).2]
  ring

end Finn.HeatPair
