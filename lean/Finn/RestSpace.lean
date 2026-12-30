-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution
public import Finn.FixedPoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-- The field produced by the linear equation for the prescribed boundary
motion, and the bilinear response to minus the tensor-product force. -/
def drive (h : Speed) (hh : Start h) : StieltjesFunction ℝ :=
  ⟨h, hh.2.1, fun _ => hh.1.continuousWithinAt⟩

def whole (a : ℝ) (h : StieltjesFunction ℝ) (v : Flow) (F : Stress) (l : ℝ) :
    Trajectory := ⟨a, h, univ, v, F, l⟩

def negativeProduct (u v : Flow) : Stress := fun t => -tensor (u t) (v t)

def flowSize (Ω : Set Plane) (v : Flow) := ⨆ t : ℝ, sizeX Ω (v t)

/-- The realization of the linear operators on the complete space with
the X norm. The representation map chooses measurable representatives.
An energy-class realization for fixed points is an explicit additional input. -/
structure RestSpace (K : Set Plane) (T : Evolution) (E : Field)
    (a : ℝ) (h : Speed) (hh : Start h)
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  rep : X → Flow
  b : X
  B : X →L[ℝ] X →L[ℝ] X
  norm_eq : ∀ x, flowSize (exterior K a) (rep x) = ENNReal.ofReal ‖x‖
  base : (whole a (drive h hh) (rep b) 0 1).Solution K T E
  response : ∀ x y, (whole a (drive h hh) (rep (B x y))
    (negativeProduct (rep x) (rep y)) 0).Solution K T E
  energy : ∀ x, x = b + B x x → WeakSolution (exterior K a) E h 0 (rep x)

def RealizationAt (K : Set Plane) (T : Evolution) (E : Field) (a : ℝ) : Prop :=
  ∀ h : Speed, ∀ hh : Start h,
    ∃ (X : Type) (_g : NormedAddCommGroup X) (_s : NormedSpace ℝ X) (_c : CompleteSpace X),
      Nonempty (RestSpace K T E a h hh X)

def LinearRealization (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∃ b > (0:ℝ), ∀ a ∈ Ioc 0 b, RealizationAt K T E a

def LinearBound (K : Set Plane) (T : Evolution) (E : Field) (a C e : ℝ) : Prop :=
  ∀ P : Trajectory, P.Solution K T E → P.a = a →
    P.X K ≤ ENNReal.ofReal C * (P.Z K + ENNReal.ofReal P.lam) ∧
    (P.Z K = 0 → P.X K ≤ ENNReal.ofReal e)

theorem whole_X (K : Set Plane) (a : ℝ) (h : StieltjesFunction ℝ)
    (v : Flow) (F : Stress) (l : ℝ) :
    (whole a h v F l).X K = flowSize (exterior K a) v := by
  simp [Trajectory.X, whole, flowSize]

theorem negativeProduct_bound (K : Set Plane) (a : ℝ) (h : StieltjesFunction ℝ)
    (w u v : Flow) (l : ℝ) :
    (whole a h w (negativeProduct u v) l).Z K ≤
      flowSize (exterior K a) u * flowSize (exterior K a) v := by
  refine iSup₂_le fun t _ => ?_
  change sizeZ (exterior K a) (-tensor (u t) (v t)) ≤ _
  have heq (M : Force) : sizeZ (exterior K a) (-M) = sizeZ (exterior K a) M := by
    simp [sizeZ, matrixSize]
  rw [heq]
  exact (product_estimate _ _ _).trans
    (mul_le_mul' (le_iSup (fun s => sizeX (exterior K a) (u s)) t)
      (le_iSup (fun s => sizeX (exterior K a) (v s)) t))

/-- Existence from rest for one small Reynolds number. The two bounds on the
linear evolution come from Proposition 7, and the product estimate is proved
directly for Euclidean vectors. -/
theorem small_rest {K : Set Plane} {T : Evolution} {E : Field} {a C e : ℝ}
    (_ha : a ∈ Ioc (0:ℝ) (1/4)) (hC : 0 < C) (he : 0 ≤ e)
    (hsmall : 4 * C * e < 1) (hb : LinearBound K T E a C e)
    (hr : RealizationAt K T E a) (h : Speed) (hh : Start h) :
    ∃ v, WeakSolution (exterior K a) E h 0 v ∧
      flowSize (exterior K a) v ≤ ENNReal.ofReal (2*e) := by
  obtain ⟨X, normed, scalar, complete, ⟨R⟩⟩ := hr h hh
  have hbase : ‖R.b‖ ≤ e := by
    have hZ : (whole a (drive h hh) (R.rep R.b) 0 1).Z K = 0 := by
      simp [Trajectory.Z, whole, sizeZ, matrixSize, zSlice]
    have hle := (hb _ R.base rfl).2 hZ
    rw [whole_X, R.norm_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff he).mp hle
  have hprod (x y : X) : ‖R.B x y‖ ≤ C * ‖x‖ * ‖y‖ := by
    have hle := (hb _ (R.response x y) rfl).1
    rw [whole_X, R.norm_eq] at hle
    simp only [whole, ENNReal.ofReal_zero, add_zero] at hle
    have hZ := negativeProduct_bound K a (drive h hh) (R.rep (R.B x y)) (R.rep x) (R.rep y) 0
    rw [R.norm_eq, R.norm_eq] at hZ
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * ‖x‖ * ‖y‖)).mp
    rw [mul_assoc, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (norm_nonneg x)]
    exact hle.trans (mul_le_mul_right hZ _)
  obtain ⟨x, ⟨hfix, hnorm⟩, _⟩ :=
    FixedPoint.small_solution R.B R.b C e hC hprod hbase hsmall
  refine ⟨R.rep x, R.energy x hfix, ?_⟩
  rw [R.norm_eq]
  exact ENNReal.ofReal_le_ofReal hnorm

end Finn
