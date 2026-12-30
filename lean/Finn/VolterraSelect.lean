-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraMixed
public import Finn.VolterraCompareHigh

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraSelect

open Window VolterraSpace VolterraBridge VolterraSolenoidal
variable {K : Set Plane} {S T : Evolution} {P : Projection}
  {a t s q : ℝ} {f v w : Field} {d h : Speed}

/-- The choice of exponent is auxiliary. An admissible output only
has to be obtained from one of the two series, at one exponent. -/
inductive Value (K : Set Plane) (S : Evolution) (P : Projection) (a : ℝ)
    (d : Speed) (f : Field) (t : ℝ) : Field → Prop where
  | low {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K S P a q)
      (hf : Good (exterior K a) q f) :
      Value K S P a d f t (D.reconstruct d f (D.solution d f) false 0 t)
  | high {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (D : VolterraTop.Inputs K S P a q)
      (hf : Good (exterior K a) q f) :
      Value K S P a d f t (D.solution d f t)

/-- All assumptions here involve only the zero-speed maps. -/
structure Compatible (K : Set Plane) (S : Evolution) (P : Projection) : Prop where
  lag : LowStokes K S P
  column : StokesColumn K S P
  parts : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ q : ℝ, 1 < q → q ≤ 2 → StokesParts K S a q 0

theorem agree (H : Compatible K S P) (hd : Drift d) (ht : 0 < t)
    (hv : Value K S P a d f t v) (hw : Value K S P a d f t w) :
    v =ᵐ[dx (exterior K a)] w := by
  cases hv with
  | low D hf =>
    cases hw with
    | low E hg => exact low_agree D E H.lag hd hf hg ht false 0
    | high E hg => exact mixed_agree D E H.column (H.parts _ D.scale _ D.lower D.upper) hd hf hg ht
  | high D hf =>
    cases hw with
    | low E hg =>
      exact (mixed_agree E D H.column (H.parts _ E.scale _ E.lower E.upper) hd hg hf ht).symm
    | high E hg => exact VolterraCompare.high_solution D E hd hf hg ht

def Represents (K : Set Plane) (S : Evolution) (P : Projection) (a : ℝ)
    (d : Speed) (f : Field) (t : ℝ) (v : Field) : Prop :=
  ∃ w, Value K S P a d f t w ∧ v =ᵐ[dx (exterior K a)] w

open Classical in
/-- A single field per positive lag and datum. When a C¹ representative
is available in the fluid, choose one. The zero fallback is used only
outside the specified input classes. -/
def choose (K : Set Plane) (S : Evolution) (P : Projection) (a : ℝ)
    (d : Speed) (f : Field) (t : ℝ) : Field :=
  if t = 0 then f else
  if h₁ : ∃ u, Represents K S P a d f t u ∧ ContDiffOn ℝ 1 u (exterior K a) then h₁.choose else
  if h₂ : ∃ w, Value K S P a d f t w then h₂.choose else 0

theorem choose_ae (H : Compatible K S P) (hd : Drift d) (ht : 0 < t)
    (hv : Value K S P a d f t v) :
    choose K S P a d f t =ᵐ[dx (exterior K a)] v := by
  rw [choose, ite_eq_right ht.ne']
  split
  · rename_i h
    obtain ⟨w,hw,he⟩ := h.choose_spec.1
    exact he.trans (agree H hd ht hw hv)
  · have h : ∃ w, Value K S P a d f t w := ⟨v,hv⟩
    rw [dite_eq_left h]
    exact agree H hd ht h.choose_spec hv

theorem choose_regular (ht : 0 < t) (hv : Value K S P a d f t v)
    (hu : ∃ u, u =ᵐ[dx (exterior K a)] v ∧ ContDiffOn ℝ 1 u (exterior K a)) :
    ContDiffOn ℝ 1 (choose K S P a d f t) (exterior K a) := by
  obtain ⟨u,he,hc⟩ := hu
  have h : ∃ u, Represents K S P a d f t u ∧ ContDiffOn ℝ 1 u (exterior K a) :=
    ⟨u,⟨v,hv,he⟩,hc⟩
  rw [choose,ite_eq_right ht.ne',dite_eq_left h]
  exact h.choose_spec.2

end Finn.VolterraSelect
