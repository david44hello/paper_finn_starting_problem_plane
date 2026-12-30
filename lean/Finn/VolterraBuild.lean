-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraSelect
public import Finn.TestedDual
public import Finn.Adjoint
public import Finn.DuhamelStress

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraSelect

open Window VolterraSpace VolterraBridge VolterraSolenoidal
variable {K : Set Plane} {S T : Evolution} {P : Projection}
  {a t s q : ℝ} {f v w : Field} {d h : Speed}

/-! A common realization for all finite exponents. The two series depend
only on the zero-speed velocity and first-column maps. This construction
also fixes the action on projected fields and the initial value of the
adjoint. The stress evolution is constructed by its own series. -/

def base (S : Evolution) : Evolution where
  forward a _ := S.forward a 0
  adjoint a _ := S.forward a 0
  projected := 0
  divergence a _ := S.divergence a 0

open Classical in
def run (K : Set Plane) (S : Evolution) (P : Projection) (a : ℝ)
    (h : Speed) (t s : ℝ) (f : Field) : Field :=
  if h = 0 then S.forward a 0 t s f else
    choose K (base S) P a (fun u => signedSpeed false h (s+u)) f (t-s)

def build (K : Set Plane) (S : Evolution) (P : Projection) : Evolution where
  forward := run K S P
  adjoint a h t s f :=
    choose K (base S) P a (fun u => signedSpeed true h (-t+u)) f (t-s)
  projected a h t s f := run K S P a h t s (P a f)
  divergence := DuhamelStress.stress K (base S) P

theorem zero_run (K : Set Plane) (S : Evolution) (P : Projection) (a : ℝ) :
    (build K S P).forward a 0 = S.forward a 0 := by
  funext t s f
  simp [build,run]

theorem zero_stress (K : Set Plane) (S : Evolution) (P : Projection) (a : ℝ) :
    (build K S P).divergence a 0 = S.divergence a 0 :=
  DuhamelStress.stress_zero K (base S) P a

theorem base_eq (K : Set Plane) (S : Evolution) (P : Projection) :
    base (build K S P) = base S := by
  simp only [base, zero_run, zero_stress]

theorem initial (K : Set Plane) (S : Evolution) (P : Projection) :
    Adjoint.Diagonal K (build K S P) := by
  intro a ha h hh t g hg hd
  simp only [build, sub_self, choose, ite_true]
  exact EventuallyEq.rfl

theorem Value.base_of (hv : Value K T P a d f t v) :
    Value K (base T) P a d f t v := by
  cases hv with
  | @low q _ D hf =>
    have B : Inputs K (base T) P a q :=
      ⟨D.scale,D.lower,D.upper,D.stokes,D.helmholtz,D.linear,D.orbit⟩
    exact .low B hf
  | @high q _ D hf =>
    have B : VolterraTop.Inputs K (base T) P a q :=
      ⟨D.scale,D.high,⟨D.laws.stokes,D.laws.helmholtz,D.laws.composition,D.laws.duality⟩,
        D.orbit,D.columns⟩
    exact .high B hf

theorem Value.of_build (hv : Value K (build K S P) P a d f t v) :
    Value K (base S) P a d f t v := by
  have h := hv.base_of
  rwa [base_eq] at h

theorem Value.zero (hv : Value K T P a 0 f t v) (ht : 0 < t) :
    v =ᵐ[dx (exterior K a)] T.forward a 0 t 0 f := by
  cases hv with
  | low D hf =>
    simp only [Inputs.reconstruct, Inputs.kernel_apply, Pi.zero_apply, zero_smul,
      integral_zero, add_zero]
    exact free_ae D.stokes D.lower D.upper D.scale hf ht false 0
  | high D hf =>
    have hd : VolterraTop.Drift 0 := ⟨measurable_const,fun _ => by simp⟩
    rw [(D.solution_spec hd hf).1.eqn t ht]
    simp only [VolterraTop.Inputs.kernel_apply, Pi.zero_apply, zero_smul,
      integral_zero, add_zero]
    exact D.laws.free_ae D.high D.scale hf ht

def Lag (K : Set Plane) (S : Evolution) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t : ℝ, s < t → ∀ q, 1 < q → ∀ f,
    Good (exterior K a) q f →
      S.forward a 0 t s f =ᵐ[dx (exterior K a)] S.forward a 0 (t-s) 0 f

theorem realize (H : Compatible K S P) (hl : Lag K S)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (b : Bool) (s : ℝ) (ht : 0 < t) (hq : 1 < q) (hf : Good (exterior K a) q f)
    (hv : Value K (build K S P) P a (fun u => signedSpeed b h (s+u)) f t v) :
    flow (build K S P) b a h (s+t) s f =ᵐ[dx (exterior K a)] v := by
  have H' : Compatible K (base S) P :=
    ⟨⟨H.lag.linear,H.lag.orbit,H.lag.lag⟩,H.column,H.parts⟩
  have hx := choose_ae H' (signed_drift hh b s) ht hv.of_build
  cases b
  · simp only [flow,Bool.false_eq_true,↓reduceIte,build,run,add_sub_cancel_left]
    split
    · rename_i hz
      subst h
      have h₀ : (fun u => signedSpeed false (0 : Speed) (s+u)) = 0 := by
        ext; simp [signedSpeed]
      rw [h₀] at hv
      have he := hv.zero ht
      rw [zero_run] at he
      have hlag := hl a ha s (s+t) (lt_add_of_pos_right s ht) q hq f hf
      rw [add_sub_cancel_left] at hlag
      exact hlag.trans he.symm
    · exact hx
  · simp only [flow,ite_true,build,neg_neg,neg_sub_neg,add_sub_cancel_left]
    exact hx

theorem low (H : Compatible K S P) (hl : Lag K S) :
    LowRep K (build K S P) P := by
  intro a q _ D b h hh s t ht f hf
  exact realize H hl D.scale hh b s ht D.lower hf (.low D hf)

theorem high (H : Compatible K S P) (hl : Lag K S) :
    VolterraTop.HighRep K (build K S P) P := by
  intro a q _ D b h hh s t ht f hf
  exact realize H hl D.scale hh b s ht (one_lt_two.trans D.high) hf (.high D hf)

theorem stress_form (K : Set Plane) (S : Evolution) (P : Projection) :
    (build K S P).divergence = DuhamelStress.stress K (base (build K S P)) P := by
  rw [base_eq]
  rfl

end Finn.VolterraSelect
