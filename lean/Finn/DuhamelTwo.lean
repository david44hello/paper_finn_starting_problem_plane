-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraMixed
public import Finn.DuhamelColumn

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelPair

open Window VolterraSpace
variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q p t s L : ℝ} {d e h : Speed} {u v f g : Field} {F : Force}
  [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]

open VolterraBridge VolterraSolenoidal

variable (D : DuhamelColumn.Inputs K T P a q) (R : Inputs K T P a q)

/-- At the common endpoint the derivative can be moved to the first
column of the stress by the fixed Stokes identity, because the zero
extension of the velocity has the reconstructed weak derivative. -/
private theorem move (hc : StokesColumn K T P) (hp : StokesParts K T a q 0)
    (hd : Drift d) (hf : Good (exterior K a) q f) (_ht : 0 < t) :
    let Y := R.solution d f
    let V := R.reconstruct d f Y false 0
    (fun u => R.kernel d false 0 t u (Y u)) =ᵐ[volume.restrict (Ioo 0 t)]
      fun u => D.kernel d t u (V u) := by
  intro Y V
  have hY := (R.solution_spec hd hf).1
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hx : ∀ g, SmoothTest univ g →
      pairing (exterior K a) (Y u) g = -pairing (exterior K a) (V u) (Dx 0 g) := by
    intro g hg
    have h : Y u = R.reconstruct d f Y true 0 u := R.first_eq hY hu.1
    rw [h]
    exact solves_derivative R 0 hp hd hf hY hu.1 hg
  have he := hc a R.scale q R.lower R.upper q D.high u t hu.2 _ _
    (Lp.memLp (V u)) (Lp.memLp (Y u)) hx
  change d u • R.op false 0 (t-u) (Y u) = d u • D.op t u (V u)
  exact congrArg (d u • ·) (Lp.ext ((R.op_ae (sub_pos.mpr hu.2) false 0 (Y u)).trans
    (he.trans (D.op_ae hu.2 (V u)).symm)))

theorem two_solution (hc : StokesColumn K T P) (hp : StokesParts K T a q 0)
    (hd : Drift d) (hf : Good (exterior K a) q f) :
    VolterraSolve.Solution (D.kernel d) (free K T a q false 0 f)
      (R.reconstruct d f (R.solution d f) false 0) := by
  have hY := (R.solution_spec hd hf).1
  refine ⟨R.reconstruct_meas hd hf hY false 0,?_,?_,?_⟩
  · intro k hk
    obtain ⟨M, hM, hb⟩ := R.reconstruct_weighted hd hf hY hk false
    refine ⟨k ^ (1/2:ℝ) * M.toReal + 1, by positivity, fun t ht => ?_⟩
    have h := hb 0 t ht
    simp only [loss, Bool.false_eq_true, ↓reduceIte, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul] at h
    have hn := ENNReal.toReal_mono hM.ne h
    rw [toReal_eNorm] at hn
    have ht' := Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : (0:ℝ) ≤ 1/2)
    exact le_trans (mul_le_mul ht' hn (norm_nonneg _) (by positivity))
      (le_add_of_nonneg_right zero_le_one)
  · intro t ht
    exact (R.integrable hd hf hY false 0 ht).integrable.congr (move D R hc hp hd hf ht)
  · intro t ht
    exact congrArg (free K T a q false 0 f t + ·)
      (integral_congr_ae (move D R hc hp hd hf ht))

include D in
/-- A common time-integral equation for velocity data in every q ≥ 2.
At q = 2 this follows from the differentiated construction. -/
theorem velocity_solution (L : LowStokes K T P) (hl : LowRep K T P)
    (hc : StokesColumn K T P) (hb : ∀ r, 1 < r → r ≤ 2 → StokesParts K T a r 0)
    (H : VolterraTop.HighStokes K T P) (hr : VolterraTop.HighRep K T P)
    (hh : MeasurableSpeed h) (b : Bool) (s : ℝ) (hf : Good (exterior K a) q f) :
    let d := fun u => signedSpeed b h (s+u)
    ∃ U, VolterraSolve.Solution (D.kernel d) (free K T a q false 0 f) U ∧
      ∀ t > 0, flow T b a h (s+t) s f =ᵐ[dx (exterior K a)] U t := by
  intro d
  have hd : Drift d := signed_drift hh b s
  rcases D.high.eq_or_lt with hq|hq
  · have hq' := one_lt_two.trans_le D.high
    have R' := L.inputs D.laws.stokes D.laws.helmholtz D.scale hq' hq.ge
    exact ⟨_,two_solution D R' hc (hb q hq' hq.ge) hd hf,
      fun _ ht => hl a q R' b h hh s _ ht f hf⟩
  · have R' := H.inputs D.laws.stokes D.laws.helmholtz D.scale hq
    exact ⟨R'.solution d f,(R'.solution_spec hd hf).1,
      fun _ ht => hr a q R' b h hh s _ ht f hf⟩

end Finn.DuhamelPair
