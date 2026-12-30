-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraCompare
public import Finn.VolterraTopBridge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraCompare
open Window

open VolterraTop VolterraSolve

/-! High-high consistency of the Section 2 construction. Both Stokes
actions can be evaluated on the same representative, at every positive
lag, even when the two Lp spaces are incomparable. -/

variable {K : Set Plane} {T : Evolution} {P : Projection}
  {a q r t u : ℝ} {f : Field} {d : Speed}
  [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
  (D : Inputs K T P a q) (E : Inputs K T P a r)

/-- The same unprojected vector is inserted into the first column
on the two sides. No hypothesis on an evolution with drift enters. -/
theorem high_kernel (d : Speed) (hut : u < t)
    {x : X (exterior K a) q} {y : X (exterior K a) r}
    (he : ⇑x =ᵐ[dx (exterior K a)] ⇑y) :
    ⇑(D.kernel d t u x) =ᵐ[dx (exterior K a)] ⇑(E.kernel d t u y) := by
  rw [D.kernel_apply, E.kernel_apply]
  exact smul_ae _ ((D.op_ae hut he).trans (E.op_ae hut (x := y) EventuallyEq.rfl).symm)

theorem high_term (hd : Drift d) (hfq : Good (exterior K a) q f)
    (hfr : Good (exterior K a) r f) (n : ℕ) (ht : 0 < t) :
    ⇑(term (D.kernel d) (free K T a q f) n t) =ᵐ[dx (exterior K a)]
      ⇑(term (E.kernel d) (free K T a r f) n t) := by
  refine term_ae (one_lt_two.trans D.high) (one_lt_two.trans E.high) ?_
    (fun _ _ hu _ _ he => high_kernel D E d hu.2 he)
    (fun t ht => ((D.solution_spec hd hfq).2 t ht).2)
    (fun t ht => ((E.solution_spec hd hfr).2 t ht).2) n ht
  intro t ht
  exact (D.laws.free_ae D.high D.scale hfq ht).trans
    (E.laws.free_ae E.high E.scale hfr ht).symm

/-- Equality of the unweighted Neumann sums for any two high exponents,
with no ordering on the exponents and no exceptional positive times. -/
theorem high_solution (hd : Drift d) (hfq : Good (exterior K a) q f)
    (hfr : Good (exterior K a) r f) (ht : 0 < t) :
    ⇑(D.solution d f t) =ᵐ[dx (exterior K a)] ⇑(E.solution d f t) :=
  hasSum_ae (one_lt_two.trans D.high) (one_lt_two.trans E.high)
    ((D.solution_spec hd hfq).2 t ht).1 ((E.solution_spec hd hfr).2 t ht).1
    (fun n => high_term D E hd hfq hfr n ht)

/-- The same identification holds for every pair of solutions in the
weighted uniqueness class. -/
theorem high_solves (hd : Drift d) (hfq : Good (exterior K a) q f)
    (hfr : Good (exterior K a) r f) {v : ℝ → X (exterior K a) q}
    {w : ℝ → X (exterior K a) r} (hv : D.Solves d f v) (hw : E.Solves d f w)
    (ht : 0 < t) : ⇑(v t) =ᵐ[dx (exterior K a)] ⇑(w t) := by
  rw [D.eq_solution hd hfq hv ht, E.eq_solution hd hfr hw ht]
  exact high_solution D E hd hfq hfr ht

/-- The constructed profiles also agree on the initial slice. -/
theorem high_profile (hd : Drift d) (hfq : Good (exterior K a) q f)
    (hfr : Good (exterior K a) r f) (ht : 0 ≤ t) :
    D.profile d f t =ᵐ[dx (exterior K a)] E.profile d f t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [D.profile_initial, E.profile_initial]
  · exact (D.profile_ae d f t h).symm.trans
      ((high_solution D E hd hfq hfr h).trans (E.profile_ae d f t h))

/-- High-high consistency from classical zero-speed data alone.
In particular HighRep, a drifted composition law and domain regularity
are not required. -/
theorem high_high (H : HighStokes K T P) (hs : Stokes K T) (hp : Helmholtz K P)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hq : 2 < q) (hr : 2 < r) (hd : Drift d)
    (hfq : Good (exterior K a) q f) (hfr : Good (exterior K a) r f) (ht : 0 < t) :
    ⇑((H.inputs hs hp ha hq).solution d f t) =ᵐ[dx (exterior K a)]
      ⇑((H.inputs hs hp ha hr).solution d f t) :=
  high_solution _ _ hd hfq hfr ht

end Finn.VolterraCompare
