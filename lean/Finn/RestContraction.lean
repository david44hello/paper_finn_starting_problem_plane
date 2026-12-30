-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestTrial
public import Finn.RestWindows
public import Finn.RestBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestEnergy

open Carrier

/-! The contraction uses the full response with boundary data. Taking
differences eliminates the boundary term, so only one linear solver is
needed. No continuity or additivity assumption on a choice of solutions
is required. -/

variable {K Ω : Set Plane} {T : Evolution} {E : Field} {a C e : ℝ}
  {h : Speed}

/-- The estimate on pairs of trial fields includes the origin. This
matters for invariance of the ball, where a uniform Lipschitz constant
alone would lose a factor of two. -/
theorem contract {Y : Type} [NormedAddCommGroup Y] [CompleteSpace Y]
    (f : Y → Y) (hC : 0 < C) (he : 0 ≤ e) (hs : 4 * C * e < 1) (hz : ‖f 0‖ ≤ e)
    (hd : ∀ x y, dist (f x) (f y) ≤ C * (‖x‖ + ‖y‖) * dist x y) :
    ∃ x, f x = x ∧ ‖x‖ ≤ 2 * e := by
  let S := Metric.closedBall (0 : Y) (2 * e)
  have bound (x : S) : ‖(x : Y)‖ ≤ 2 * e := mem_closedBall_zero_iff.mp x.property
  have maps (x : S) : f x ∈ S := by
    apply mem_closedBall_zero_iff.mpr
    have hx := bound x
    have hm := hd x 0
    rw [norm_zero, add_zero, dist_zero_right] at hm
    calc
      ‖f x‖ ≤ dist (f x) (f 0) + ‖f 0‖ := by
        simpa only [dist_zero_right] using dist_triangle (f x) (f 0) 0
      _ ≤ C * ‖(x : Y)‖ * ‖(x : Y)‖ + e := add_le_add hm hz
      _ ≤ C * (2 * e) * (2 * e) + e := by gcongr
      _ ≤ 2 * e := by linarith only [mul_le_mul_of_nonneg_right hs.le he]
  let g : S → S := fun x => ⟨f x,maps x⟩
  have hc : ContractingWith ⟨4 * C * e, by positivity⟩ g := by
    refine ⟨hs,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x) (f y) ≤ 4 * C * e * dist (x : Y) (y : Y)
    apply (hd x y).trans
    have hx := bound x
    have hy := bound y
    rw [show 4 * C * e = C * (2 * e + 2 * e) by ring]
    gcongr
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self (by positivity)⟩⟩
  have : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let x : S := hc.fixedPoint g
  exact ⟨x, congrArg Subtype.val hc.fixedPoint_isFixedPt, bound x⟩

structure Inputs (K : Set Plane) (T : Evolution) (E : Field) : Prop where
  exists_linear : Existence K E
  formula : Representation K T E
  windows : LocalFour K T E

theorem localFour_of_window {P : Window.Projection}
    (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Smoothing.Projected K T P) :
    LocalFour K T E := by
  intro a ha h hh l hl F hF hz v hv hd k hk
  have hZ : (whole a (drive h hh) v F l).Z K < ⊤ := by
    simpa [Trajectory.Z, whole, forceSize] using hz
  exact RestBound.local_four (Q := whole a (drive h hh) v F l) hK hE hw hp hid ha hl
    rfl hh (fun t ht => ⟨hv.rest t ht,hF.rest t ht⟩) hZ hF.joint hv.weak hd k hk

theorem solution_mem (hr : Inputs K T E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hb : LinearBound K T E a C e) (hh : Start h) {u v : Flow}
    (hu : Carrier.Mem (exterior K a) u) (hv : Linear (exterior K a) E h 1 (force u) v) :
    Carrier.Mem (exterior K a) v := by
  have hz := force_finite hu
  have hx := (global_bounds hr.formula hr.windows ha hb hh ⟨zero_le_one,le_rfl⟩
    (force_load hu) hz hv).1
  refine ⟨hv.joint,?_,hv.rest,hx.trans_lt (by finiteness)⟩
  intro t
  rcases le_total 0 t with ht|ht
  · exact (hv.weak.1 t ht).aestronglyMeasurable
  · rw [hv.rest t ht]
    exact aestronglyMeasurable_zero

theorem response_bound (hr : Inputs K T E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hb : LinearBound K T E a C e) (hE : Lift E) (hh : Start h) (hC : 0 < C)
    (hf : far ⊆ exterior K a) (ho : MeasurableSet (exterior K a))
    (x y : X (exterior K a)) {u v : Flow}
    (hu : Linear (exterior K a) E h 1 (force (field x)) u)
    (hv : Linear (exterior K a) E h 1 (force (field y)) v) :
    flowSize (exterior K a) (u-v) ≤ ENNReal.ofReal (C * (‖x‖ + ‖y‖) * dist x y) := by
  have hd := force_delta hf ho x y
  have hs := (force_load (field_mem hf ho x)).sub (force_load (field_mem hf ho y))
  have hdiff := Linear.sub hE hu hv
  have hlt := hd.trans_lt (by finiteness)
  have hx := (global_bounds hr.formula hr.windows ha hb hh ⟨le_rfl,zero_le_one⟩
    hs hlt hdiff).1
  rw [ENNReal.ofReal_zero, add_zero] at hx
  rw [mul_assoc, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact hx.trans (mul_le_mul_right hd _)

/-- Existence in the energy class for the start from rest. For arbitrary
trial fields in X, solve with the prescribed signed stress and apply
Proposition 7 on finite windows. At the fixed point we use the solution
itself as representative and transfer only the forcing in the weak equation. -/
theorem small_rest (hK : Body K) (hE : Lift E) (hr : Inputs K T E)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hC : 0 < C) (he : 0 ≤ e) (hsmall : 4 * C * e < 1)
    (hb : LinearBound K T E a C e) (h : Speed) (hh : Start h) :
    ∃ v, WeakSolution (exterior K a) E h 0 v ∧
      flowSize (exterior K a) v ≤ ENNReal.ofReal (2*e) := by
  let Ω := exterior K a
  have hf := Far.far_subset_exterior hK ha
  have ho := Tested.measurable_exterior hK a
  have : CompleteSpace (X Ω) := Carrier.complete hf
  have ht (x : X Ω) := field_mem hf ho x
  choose w hw using fun x : X Ω =>
    hr.exists_linear a ha h hh (force (field x)) (force_load (ht x))
  have hm (x : X Ω) := solution_mem hr ha hb hh (ht x) (hw x)
  let f : X Ω → X Ω := fun x => Carrier.mk hf (w x) (hm x)
  have hn (x : X Ω) : flowSize Ω (w x) = ENNReal.ofReal ‖f x‖ :=
    Carrier.norm_mk hf (w x) (hm x)
  have hz : ‖f 0‖ ≤ e := by
    have hi := (global_bounds hr.formula hr.windows ha hb hh ⟨zero_le_one, le_rfl⟩
      (force_load (ht 0)) (force_finite (ht 0)) (hw 0)).2 (force_zero hf ho)
    exact (ENNReal.ofReal_le_ofReal_iff he).mp ((hn 0).symm.le.trans hi)
  have hrep (x : X Ω) (t : ℝ) : w x t =ᵐ[dx Ω] rep (f x) t :=
    (Carrier.rep_mk hf _ (hm x) t).symm
  have hd (x y : X Ω) : dist (f x) (f y) ≤ C * (‖x‖ + ‖y‖) * dist x y := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
      0 ≤ C * (‖x‖ + ‖y‖) * dist x y)).mp
    rw [← sub_size hf (hrep x) (hrep y)]
    exact response_bound hr ha hb hE hh hC hf ho x y (hw x) (hw y)
  obtain ⟨x,hx,hball⟩ := contract f hC he hsmall hz hd
  refine ⟨w x,fixed_weak (hw x) (ht x) ?_, (hn x).trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  · intro t
    have hhx := hrep x t
    rw [hx] at hhx
    exact hhx.trans (field_ae ho x t).symm
  · rwa [hx]

end Finn.RestEnergy
