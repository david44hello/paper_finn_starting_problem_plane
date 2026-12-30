-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelData
public import Finn.DuhamelTwo

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelPair

open Window VolterraSpace
variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q p t s L : ℝ} {d e h : Speed} {u v f g : Field} {F : Force}
  [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : DuhamelColumn.Inputs K T P a q) (E : Inputs K T P a p)
  {Z U : ℝ → X (exterior K a) q} {Y : ℝ → X (exterior K a) p}
  {j : Bool} {J : Fin 2 → X (exterior K a) p →L[ℝ] ℝ}

open VolterraBridge VolterraSolenoidal

def speed (b : Bool) (h : Speed) (s : ℝ) : Speed :=
  fun u => signedSpeed b h (s+u)

private theorem test_good (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a)))
    (E : Inputs K T P a p) : Good (exterior K a) p (P a g) := by
  obtain ⟨_,_,h⟩ := E.helmholtz p E.lower
  exact ⟨(h _ E.scale g hg).1,(h _ E.scale g hg).2.1⟩

private theorem free_high (hf : Good (exterior K a) q f) (ht : 0 < t)
    (D : DuhamelColumn.Inputs K T P a q) :
    ⇑(free K T a q false 0 f t) =ᵐ[dx (exterior K a)] T.forward a 0 t 0 f := by
  rcases D.high.eq_or_lt with he|he
  · exact free_ae D.laws.stokes (one_lt_two.trans_le D.high) he.ge D.scale hf ht false 0
  · exact D.laws.free_ae he D.scale hf ht

include E in
theorem clock (hp : Real.HolderConjugate q p) (hl : LowStokes K T P)
    (hZ : FreePair K T P a hp Z j J) (hh : MeasurableSpeed h) (b : Bool) (hst : s < t)
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a)))
    (hU : VolterraSolve.Solution (D.kernel (speed b h s)) Z U)
    (hu : u =ᵐ[dx (exterior K a)] U (t-s)) :
    let e := speed (!b) h (-t)
    pairing (exterior K a) u g =
      ∑ i, J i (E.reconstruct e (P a g) (E.solution e (P a g)) j i (t-s)) := by
  have hd : Drift (speed b h s) := signed_drift hh b s
  have he : Drift (speed (!b) h (-t)) := signed_drift hh (!b) (-t)
  have hv := (E.solution_spec he (test_good hg E)).1
  exact (congr_left hu g).trans (dual (d := speed b h s) D E hp hl hZ (sub_pos.mpr hst)
    (reflect_sign h b s t) hd he hg hU hv)

include D E in
theorem velocity (hp : Real.HolderConjugate q p) (L : LowStokes K T P)
    (hl : LowRep K T P) (hc : StokesColumn K T P)
    (hb : ∀ r, 1 < r → r ≤ 2 → StokesParts K T a r 0)
    (H : VolterraTop.HighStokes K T P) (hr : VolterraTop.HighRep K T P)
    (hh : MeasurableSpeed h) (b : Bool) (hst : s < t)
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a)))
    (hf : Good (exterior K a) q f) :
    pairing (exterior K a) (flow T b a h t s f) g =
      pairing (exterior K a) f (flow T (!b) a h (-s) (-t) (P a g)) := by
  obtain ⟨U,hU,hagree⟩ := velocity_solution D L hl hc hb H hr hh b s hf
  have hu := hagree (t-s) (sub_pos.mpr hst)
  rw [add_sub_cancel] at hu
  have hz := velocity_free hp hf _ (fun _ ht => free_high hf ht D) D.laws D.scale D.high
  refine (clock D E hp L hz hh b hst hg hU hu).trans (velocity_value hp hf.1 ?_)
  have hx := hl a p E (!b) h hh (-t) (t-s) (sub_pos.mpr hst) _ (test_good hg E)
  rw [show -t+(t-s) = -s by ring] at hx
  exact hx.symm

include D E in
theorem force (hK : Body K) (hp : Real.HolderConjugate q p)
    (L : LowStokes K T P) (hi : Interior K T) (hl : LowRep K T P)
    (hh : MeasurableSpeed h) (hst : s < t)
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a)))
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    pairing (exterior K a) (DuhamelStress.stress K T P a h t s F) g =
      -(∫ y, pair (F y) (grad (T.adjoint a h t s (P a g)) y) ∂dx (exterior K a)) := by
  have hd := signed_drift hh false s
  have hU := (DuhamelStress.solution_spec D hd hf).1
  have hu := DuhamelStress.stress_ae D hh hst hf
  refine (clock D E hp L (stress_free D hp hf) hh false hst hg hU hu).trans
    (stress_value hp hf ?_)
  intro i
  have he := component_eq hK hi hl E hh true (-t) (sub_pos.mpr hst) (test_good hg E) true i
  rw [show -t+(t-s) = -s by ring] at he
  simpa only [component,flow,Bool.not_false,ite_true,neg_neg] using! he.symm

end Finn.DuhamelPair
