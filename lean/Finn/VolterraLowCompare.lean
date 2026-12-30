-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraLow
public import Finn.VolterraSolenoidal
public import Finn.VolterraCompare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraBridge

open Window VolterraSpace VolterraSolenoidal VolterraCompare
variable {K : Set Plane} {T : Evolution} {P : Projection}
    {q r a t : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    (D : Inputs K T P a q) {d : Speed} {f : Field}

/-! At a fixed scale, low-exponent constructions agree on intersections.
Each operator acts on its own Lᵖ space. The time integrals are compared
through the bounded functionals given by smooth compact tests. -/

variable (E : Inputs K T P a r)

private theorem kernel_ae (L : LowStokes K T P)
    (j : Bool) (i : Fin 2) {s : ℝ} (hst : s < t)
    {x : X (exterior K a) q} {y : X (exterior K a) r}
    (he : ⇑x =ᵐ[dx (exterior K a)] ⇑y) :
    ⇑(D.kernel d j i t s x) =ᵐ[dx (exterior K a)] ⇑(E.kernel d j i t s y) := by
  apply VolterraCompare.smul_ae
  have ht := sub_pos.mpr hst
  have h := L.lag a D.scale q D.lower D.upper 0 (t-s) ht _ _ (Lp.memLp x) he j i
  rw [sub_zero] at h
  exact (D.op_ae ht j i x).trans (h.trans (E.op_ae ht j i y).symm)

theorem step_ae (L : LowStokes K T P) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hf' : Good (exterior K a) r f)
    (n : ℕ) (ht : 0 < t) :
    ⇑(neumann D d f n t) =ᵐ[dx (exterior K a)] ⇑(neumann E d f n t) := by
  induction n generalizing t with
  | zero =>
    exact (free_ae D.stokes D.lower D.upper D.scale hf ht true 0).trans
      (free_ae E.stokes E.lower E.upper E.scale hf' ht true 0).symm
  | succ n ih =>
    refine setIntegral_ae D.lower E.lower measurableSet_Ioo
      (neumann_integrable D hd hf n true 0 ht)
      (neumann_integrable E hd hf' n true 0 ht) fun u hu => ?_
    exact kernel_ae D E L true 0 hu.2 (ih hu.1)

theorem low_agree (L : LowStokes K T P) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hf' : Good (exterior K a) r f)
    (ht : 0 < t) (j : Bool) (i : Fin 2) :
    ⇑(D.reconstruct d f (D.solution d f) j i t) =ᵐ[dx (exterior K a)]
      ⇑(E.reconstruct d f (E.solution d f) j i t) := by
  obtain ⟨hD,hD'⟩ := D.solution_spec hd hf
  obtain ⟨hE,hE'⟩ := E.solution_spec hd hf'
  refine add_ae ((free_ae D.stokes D.lower D.upper D.scale hf ht j i).trans
    (free_ae E.stokes E.lower E.upper E.scale hf' ht j i).symm) ?_
  refine setIntegral_ae D.lower E.lower measurableSet_Ioo (D.integrable hd hf hD j i ht)
    (E.integrable hd hf' hE j i ht) fun u hu => kernel_ae D E L j i hu.2 ?_
  exact hasSum_ae D.lower E.lower (hD' u hu.1) (hE' u hu.1)
    (fun n => step_ae D E L hd hf hf' n hu.1)

end Finn.VolterraBridge
