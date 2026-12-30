-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelColumn
public import Finn.VolterraLow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelPair

open Window VolterraSpace
variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q p t s L : ℝ} {d e h : Speed} {u v f g : Field} {F : Force}
  [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]

def bilinear (Ω : Set Plane) (hp : Real.HolderConjugate q p) :
    X Ω q →L[ℝ] X Ω p →L[ℝ] ℝ := by
  let := hp.ennrealOfReal
  exact (innerSL ℝ (E := Vec)).lpPairing (dx Ω) (ENNReal.ofReal q) (ENNReal.ofReal p)

theorem pair_eq (hp : Real.HolderConjugate q p) {x : X Ω q} {y : X Ω p}
    (hx : ⇑x =ᵐ[dx Ω] u) (hy : ⇑y =ᵐ[dx Ω] v) :
    bilinear Ω hp x y = pairing Ω u v := by
  let := hp.ennrealOfReal
  rw [bilinear, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hx,hy] with z hz hz'
  rw [hz,hz']
  rfl

variable (D : DuhamelColumn.Inputs K T P a q) (E : Inputs K T P a p)

/-- The adjoint identity on the column map needed for the two convolutions.
Only a zero-speed duality is used. -/
theorem transpose (hp : Real.HolderConjugate q p) (hl : VolterraBridge.LowStokes K T P)
    (ht : s < t) (x : X (exterior K a) q) (y : X (exterior K a) p) :
    bilinear (exterior K a) hp (D.op t s x) y =
      -bilinear (exterior K a) hp x (E.op true 0 (t-s) y) := by
  have hX : ⇑(D.op t s x) =ᵐ[dx (exterior K a)] ⇑(D.op t s x) := EventuallyEq.rfl
  rw [pair_eq hp hX EventuallyEq.rfl, pair_eq hp EventuallyEq.rfl (E.op_ae (sub_pos.mpr ht) true 0 y)]
  have hc : MemLp y (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) := by
    rw [hp.conjExponent_eq]
    exact Lp.memLp y
  refine (D.col_pair ht hc x).trans (congrArg Neg.neg ?_)
  have he := hl.lag a D.scale p E.lower E.upper s t ht y y (Lp.memLp y) EventuallyEq.rfl true 0
  apply integral_congr_ae
  filter_upwards [he] with z hz
  exact congrArg (inner ℝ (x z)) hz.symm

/-- Reflecting the time axis reverses the drift sign. -/
theorem reflect_sign (h : Speed) (b : Bool) (s t r : ℝ) :
    signedSpeed (!b) h (-t+r) = -signedSpeed b h (s+(t-s-r)) := by
  cases b <;> simp [signedSpeed] <;> ring_nf

theorem transpose_kernel (hp : Real.HolderConjugate q p)
    (hl : VolterraBridge.LowStokes K T P) (d : Speed)
    (he : ∀ r, e r = -d (L-r)) (ht : s < t)
    (x : X (exterior K a) q) (y : X (exterior K a) p) :
    d t * bilinear (exterior K a) hp (D.kernel d t s x) y =
      d s * bilinear (exterior K a) hp x (E.kernel e true 0 (L-s) (L-t) y) := by
  have hc : E.kernel e true 0 (L-s) (L-t) y = -d t • E.op true 0 (t-s) y := by
    rw [Inputs.kernel, show L-s-(L-t) = t-s by ring, he, sub_sub_cancel]
    rfl
  rw [D.kernel_apply, hc, map_smul, map_smul, smul_eq_mul]
  change d t * (d s * bilinear _ hp (D.op t s x) y) = _
  rw [transpose D E hp hl ht]
  ring

end Finn.DuhamelPair
