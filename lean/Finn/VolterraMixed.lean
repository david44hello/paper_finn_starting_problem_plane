-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraVelocitySeries
public import Finn.VolterraTopBridge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraBridge

open Window VolterraSpace VolterraSolenoidal VolterraCompare
variable {K : Set Plane} {T : Evolution} {P : Projection}
    {q r a t : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    (D : Inputs K T P a q) {d : Speed} {f : Field}

/-- The fixed Stokes operator acts on the first column by applying
the projected semigroup to the weak derivative. Both fields are
extended by zero before taking this derivative. No evolution with
nonzero drift occurs in this identity. -/
def StokesColumn (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ q : ℝ, 1 < q → q ≤ 2 → ∀ r : ℝ, 2 ≤ r →
  ∀ s t : ℝ, s < t → ∀ u w : Field,
    let Ω := exterior K a
    MemLp u (ENNReal.ofReal r) (dx Ω) → MemLp w (ENNReal.ofReal q) (dx Ω) →
    (∀ g, SmoothTest univ g → pairing Ω w g = -pairing Ω u (Dx 0 g)) →
    T.forward a 0 (t-s) 0 (P a w) =ᵐ[dx Ω] T.divergence a 0 t s (column u)

variable (E : VolterraTop.Inputs K T P a r)

theorem mixed_term (hc : StokesColumn K T P) (hp : StokesParts K T a q 0)
    (hd : Drift d) (hf : Good (exterior K a) q f) (hf' : VolterraTop.Good (exterior K a) r f)
    (n : ℕ) (ht : 0 < t) :
    ⇑(step D d f n t) =ᵐ[dx (exterior K a)]
      ⇑(VolterraSolve.term (E.kernel d) (VolterraTop.free K T a r f) n t) := by
  induction n generalizing t with
  | zero =>
    exact (free_ae D.stokes D.lower D.upper D.scale hf ht false 0).trans
      (E.laws.free_ae E.high E.scale hf' ht).symm
  | succ n ih =>
    refine setIntegral_ae D.lower (one_lt_two.trans E.high) measurableSet_Ioo
      (neumann_integrable D hd hf n false 0 ht)
      (((E.solution_spec hd hf').2 t ht).2 n) fun u hu => ?_
    let V := VolterraSolve.term (E.kernel d) (VolterraTop.free K T a r f) n u
    let Y := neumann D d f n u
    have he := ih hu.1
    have hc' := hc a D.scale q D.lower D.upper r E.high.le u t hu.2 V Y (Lp.memLp V) (Lp.memLp Y)
      (fun g hg => (step_derivative D hp hd hf n hu.1 hg).trans
        (congrArg Neg.neg (congr_left he (Dx 0 g))))
    exact VolterraCompare.smul_ae (d u) ((D.op_ae (sub_pos.mpr hu.2) false 0 Y).trans
      (hc'.trans (E.op_ae hu.2 (x := V) EventuallyEq.rfl).symm))

/-- The two different Volterra problems construct the same velocity on
their common data. This holds at each positive time, without any
continuity in time of the drift or of the representatives. -/
theorem mixed_agree (hc : StokesColumn K T P) (hp : StokesParts K T a q 0)
    (hd : Drift d) (hf : Good (exterior K a) q f) (hf' : VolterraTop.Good (exterior K a) r f)
    (ht : 0 < t) :
    ⇑(D.reconstruct d f (D.solution d f) false 0 t) =ᵐ[dx (exterior K a)]
      ⇑(E.solution d f t) :=
  hasSum_ae D.lower (one_lt_two.trans E.high) (step_sum D hd hf ht)
    ((E.solution_spec hd hf').2 t ht).1 (fun n => mixed_term D E hc hp hd hf hf' n ht)

end Finn.VolterraBridge
