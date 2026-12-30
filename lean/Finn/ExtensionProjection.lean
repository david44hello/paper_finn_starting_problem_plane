-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ExtensionHistory
public import Finn.ExtensionDerivative
public import Finn.ExtensionSemigroup

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

open Adjoint ShiftDrift

/-! ## The negative-time formula from an unshifted kernel identity

On a solenoidal heat field the projected divergence of its gradient is
the Laplacian. The hypothesis below spells out exactly the action of the
projected kernel on these inputs. It involves neither drift nor cutoff.
-/

def ProjectedGradient (L : HeatKernel) (u : Field) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ x : Plane,
    Integrable (fun z => L a (x-z) (grad (heat u b) z)) ∧
    (∫ z, L a (x-z) (grad (heat u b) z)) = rate u (a+b) x

variable {u : Field} {s t : ℝ} {n : ℕ} {L : HeatKernel}

theorem primitive_neg (h : Speed) (hs : s ≤ 0) : primitive (extendOne h) s = s := by
  rw [primitive, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs,
    integral_Ioc_eq_integral_Ioo]
  have he : (∫ r in Ioo s 0, extendOne h r) = (∫ _ in Ioo s 0, (1 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ hr => ite_eq_left hr.2
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_const]
  simp

private theorem cancel_shift (y z : Plane) (D s : ℝ) :
    y - z - (D - s, 0) = y - (D, 0) - (z - (s, 0)) := by
  ext <;> simp
  ring

/-- The drift on the negative half-line cancels exactly against the
translation in the backward heat extension. -/
theorem ProjectedGradient.past_slice (hp : ProjectedGradient L u) (h : Speed)
    (ht : 0 < t) (hs : s < 0) (y : Plane) :
    (∫ z : Plane, L (t-s) (y-z-(primitive (extendOne h) t -
      primitive (extendOne h) s, 0)) (past u s z)) =
    (-2 : ℝ) • rate u (t - 2*s) (y - (primitive (extendOne h) t, 0)) := by
  let x := y - (primitive (extendOne h) t, 0)
  let F := fun z => L (t-s) (x-z) (grad (heat u (-s)) z)
  have he := (hp (t-s) (-s) (by linarith) (by linarith) x).2
  rw [show t-s + -s = t-2*s by ring] at he
  calc
    _ = ∫ z, (-2 : ℝ) • F (z - (s, 0)) := by
      simp only [primitive_neg h hs.le, cancel_shift, past, grad_backward,
        abs_of_neg hs, map_smul, F, x]
    _ = _ := by rw [integral_smul, integral_sub_right_eq_self, show (∫ z, F z) = _ from he]

/-- The initial field at −n, propagated to time t, is one Gaussian at
lag t + 2n. This equality follows from the proved L² semigroup law. -/
theorem remainder_eq (hu : MemLp u 2 volume) (h : Speed) (hn : 0 < n)
    (ht : 0 < t) (y : Plane) :
    remainder h u n t y = heat u (t - 2 * -(n : ℝ)) (y - (primitive (extendOne h) t, 0)) := by
  let x := y - (primitive (extendOne h) t, 0)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let F := fun z => heatDensity (t - -(n : ℝ)) (x-z) • heat u n z
  have he : remainder h u n t y = ∫ z, F (z - (-(n : ℝ), 0)) := by
    rw [remainder, primitive_neg h (neg_nonpos.mpr hn'.le), heat]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [F, x, backward]
    rw [abs_neg, abs_of_pos hn', sub_right_comm y _ z, cancel_shift]
  rw [he, integral_sub_right_eq_self]
  change heat (heat u n) (t - -(n : ℝ)) x = _
  rw [heat_semigroup hu (by linarith) hn', show t - -(n : ℝ) + n = t - 2 * -(n : ℝ) by ring]

/-- Integrate the rate along s ↦ t − 2s. Both the derivative and its
continuity on this interval come from the differentiated Gaussian. -/
theorem rate_integral (hu : MemLp u 2 volume) (ht : 0 < t) (hs : s ≤ 0) (x : Plane) :
    (∫ r in Ioo s 0, (-2 : ℝ) • rate u (t - 2*r) x) =
      heat u t x - heat u (t - 2*s) x := by
  let f := fun r => heat u (t - 2*r) x
  let g := fun r => (-2 : ℝ) • rate u (t - 2*r) x
  have hd (r : ℝ) (hr : r ∈ uIcc s 0) : HasDerivAt f (g r) r := by
    rw [uIcc_of_le hs] at hr
    have hr' : 0 < t - 2*r := by linarith [hr.2]
    have hlin : HasDerivAt (fun q : ℝ => t - 2*q) (-2) r := by
      simpa using (((hasDerivAt_id' r).const_mul 2).const_sub t)
    exact (heat_rate hu hr' x).2.scomp r hlin
  have hc : ContinuousOn g (Icc s 0) := by
    intro r hr
    have hr' : 0 < t - 2*r := by linarith [hr.2]
    have hl : ContinuousAt (fun q : ℝ => t - 2*q) r := by fun_prop
    have hw := (continuousAt_rate hu hr' x).comp' (f := fun q => t - 2*q) hl
    have hc0 : ContinuousAt (fun _ : ℝ => (-2 : ℝ)) r := continuousAt_const
    exact (hc0.smul hw).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc hs)
  rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo] at he
  simpa only [f, g, mul_zero, sub_zero] using he

/-- The remaining projected-kernel identity suffices for every drift and
every horizon. No finite Duhamel formula needs to be postulated separately. -/
theorem ProjectedGradient.pastFormula (hp : ProjectedGradient L u) (hu : MemLp u 2 volume)
    (h : Speed) (T : ℝ) : PastFormula h L u T := by
  intro n hn
  refine Eventually.of_forall fun y => ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have he := rate_integral hu ht.1 (show -(n : ℝ) ≤ 0 by simp)
    (y - (primitive (extendOne h) t, 0))
  rw [remainder_eq hu h hn ht.1, ← sub_eq_iff_eq_add', propagated, ← he]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hs => (hp.past_slice h ht.1 hs.2 y).symm

end Finn.Extension
