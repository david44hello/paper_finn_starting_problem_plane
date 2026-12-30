-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FreeLiftContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.FreeLift

open Finn.Weak Finn.Tested

open Finn.Adjoint

/-! The Gaussian solves the backward equation in the earlier time r.
We differentiate its explicit density along a curve, then identify its
first and second coordinate derivatives in the spatial variable y. -/

variable {τ d t r : ℝ} {h : Speed}

def kernel (τ d : ℝ) (z y : Plane) : ℝ := heatDensity τ (y + (d,0) - z)

theorem smooth_kernel (τ d : ℝ) (z : Plane) : ContDiff ℝ ∞ (kernel τ d z) := by
  have hq : ∀ y : Plane, radius y ^ 2 = y.1 ^ 2 + y.2 ^ 2 :=
    fun _ => Real.sq_sqrt (by positivity)
  unfold kernel heatDensity
  simp only [hq, div_eq_mul_inv]
  fun_prop

/-- Chain rule for the normalized two-dimensional density. -/
private theorem along {a x y : ℝ → ℝ} {a' x' y' : ℝ}
    (ha : HasDerivAt a a' r) (hx : HasDerivAt x x' r) (hy : HasDerivAt y y' r)
    (hpos : 0 < a r) :
    HasDerivAt (fun u => heatDensity (a u) (x u, y u))
      (heatDensity (a r) (x r, y r) *
        (((x r ^ 2 + y r ^ 2) / (4 * a r ^ 2) - 1 / a r) * a' -
          (x r * x' + y r * y') / (2 * a r))) r := by
  have hs (u : ℝ) : radius (x u, y u) ^ 2 = x u ^ 2 + y u ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [heatDensity, hs]
  convert (((((hx.pow 2).add (hy.pow 2)).neg.div (ha.const_mul 4)
    (by positivity)).exp).div (ha.const_mul (4 * Real.pi)) (by positivity)) using 1
  simp only [Pi.div_apply, Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

private def coord (i : Fin 2) (w : Plane) : ℝ := if i = 0 then w.1 else w.2

private theorem along_axis (hτ : 0 < τ) (d : ℝ) (z y : Plane) (i : Fin 2) :
    HasDerivAt (fun u : ℝ => kernel τ d z (y + u • axis i))
      (kernel τ d z y * (-coord i (y + (d,0) - z) / (2*τ))) 0 := by
  have hx := ((((hasDerivAt_id' (0 : ℝ)).mul_const (axis i).1).const_add y.1).add_const
    d).sub_const z.1
  have hy := ((((hasDerivAt_id' (0 : ℝ)).mul_const (axis i).2).const_add y.2).add_const
    0).sub_const z.2
  convert along (hasDerivAt_const (0 : ℝ) τ) hx hy hτ using 1
  · rfl
  congr 1
  · unfold kernel
    congr 1
    ext <;> simp
  fin_cases i <;> simp [axis, coord] <;> ring

private theorem first (hτ : 0 < τ) (d : ℝ) (z : Plane) (i : Fin 2) :
    Dx i (kernel τ d z) = fun y => kernel τ d z y * (-coord i (y + (d,0) - z) / (2*τ)) := by
  funext y
  have hf := ((smooth_kernel τ d z).differentiable (by simp) y).hasFDerivAt
  exact (hf.hasLineDerivAt (axis i)).unique (along_axis hτ d z y i)

private theorem second (hτ : 0 < τ) (d : ℝ) (z y : Plane) (i : Fin 2) :
    Dx i (Dx i (kernel τ d z)) y =
      kernel τ d z y * (coord i (y + (d,0) - z) ^ 2 / (4*τ^2) - 1/(2*τ)) := by
  have hc : HasDerivAt (fun u : ℝ => coord i (y + u • axis i + (d,0) - z)) 1 0 := by
    fin_cases i
    · simpa [coord, axis] using
        ((((hasDerivAt_id' (0 : ℝ)).const_add y.1).add_const d).sub_const z.1)
    · simpa [coord, axis] using
        (((hasDerivAt_id' (0 : ℝ)).const_add y.2).sub_const z.2)
  have hm : ContDiff ℝ ∞ (Dx i (kernel τ d z)) :=
    ((smooth_kernel τ d z).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hf := ((hm.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt (axis i))
  change HasDerivAt (fun u : ℝ => Dx i (kernel τ d z) (y + u • axis i))
    (Dx i (Dx i (kernel τ d z)) y) 0 at hf
  conv at hf => arg 1; simp only [first hτ d z i]
  refine (hf.unique ((along_axis hτ d z y i).mul (hc.neg.div_const (2*τ)))).trans ?_
  simp only [zero_smul, add_zero]
  field_simp
  ring

/-- The time derivative of the kernel before integration by parts. -/
def rate (h : Speed) (t r : ℝ) (z y : Plane) : ℝ :=
  let w := y + (displacement h t r, 0) - z
  kernel (t-r) (displacement h t r) z y *
    (1 / (t-r) - (w.1^2 + w.2^2) / (4*(t-r)^2) + w.1 * h r / (2*(t-r)))

theorem deriv_kernel (hh : Continuous h) (hrt : r < t) (z y : Plane) :
    HasDerivAt (fun u => kernel (t-u) (displacement h t u) z y)
      (rate h t r z y) r := by
  have hx := ((deriv_displacement hh t r).const_add y.1).sub_const z.1
  have hy := hasDerivAt_const r (y.2 + 0 - z.2)
  convert along ((hasDerivAt_id' r).const_sub t) hx hy (sub_pos.mpr hrt) using 1
  · rfl
  change kernel (t-r) (displacement h t r) z y * _ =
    kernel (t-r) (displacement h t r) z y * _
  congr 1
  simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add]
  ring

/-- The backward heat equation with drift, pointwise for positive lag. -/
theorem backward (h : Speed) (hrt : r < t) (z y : Plane) :
    let K := kernel (t-r) (displacement h t r) z
    rate h t r z y = -h r * Dx 0 K y - (Dx 0 (Dx 0 K) y + Dx 1 (Dx 1 K) y) := by
  dsimp only
  have hp := sub_pos.mpr hrt
  rw [second hp, second hp, first hp]
  simp only [rate, coord, ite_true, one_ne_zero, ite_false]
  field_simp
  ring

end Finn.FreeLift
