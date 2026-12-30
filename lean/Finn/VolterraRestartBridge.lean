-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraRestart
public import Finn.VolterraLow
public import Finn.VolterraTopRestart

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraRestart

open Window VolterraSpace VolterraBridge

/-! Section 2. Restart the chosen representatives of the two velocity
evolutions using the zero-speed laws and uniqueness of the translated
Volterra solution. Both clocks use the same signed drift convention. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection} {a q s t : ℝ}
  {f g : Field} {h : Speed}

/-- The autonomous laws on all low exponents and scales. -/
def LowLaws (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ q : ℝ, 1 < q → q ≤ 2 → Laws K T P a q

private theorem transport (hf : Good Ω q f) (he : f =ᵐ[dx Ω] g) : Good Ω q g := by
  refine ⟨hf.1.ae_eq he, fun φ hφ => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) (hf.2 φ hφ)
  filter_upwards [he] with y hy
  rw [hy]

theorem flow_good (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hr : LowRep K T P) (H : Laws K T P a q)
    (b : Bool) (hq : 1 < q) (hq' : q ≤ 2) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hf : Good (exterior K a) q f) :
    Good (exterior K a) q (flow T b a h t s f) := by
  let := exponent_fact hq
  let D := L.inputs hs hp ha hq hq'
  have hd := signed_drift hh b s
  have hu := sub_pos.mpr hst
  have he := hr a q D b h hh s (t-s) hu f hf
  rw [add_sub_cancel] at he
  exact transport (reconstruct_good D H hd hf (D.solution_spec hd hf).1 hu) he.symm

/-- Low-exponent propagation for either orientation, including q = 2.
The restart uses the actual representative at t as initial datum. -/
theorem propagates (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hr : LowRep K T P) (H : LowLaws K T P)
    (b : Bool) (hq : 1 < q) (hq' : q ≤ 2) :
    Propagates K T (velocity T b) b q := by
  intro a ha h hh s t hst f hf
  let := exponent_fact hq
  let D := L.inputs hs hp ha hq hq'
  let d := fun r => signedSpeed b h (s+r)
  have hd : Drift d := signed_drift hh b s
  have hY := (D.solution_spec hd hf).1
  have Hq := H a ha q hq hq'
  have hu := sub_pos.mpr hst
  have he := hr a q D b h hh s (t-s) hu f hf
  rw [add_sub_cancel] at he
  have hg := transport (reconstruct_good D Hq hd hf hY hu) he.symm
  refine ⟨hg.1.aestronglyMeasurable,hg.2,?_⟩
  intro t' ht'
  have h₁ := hr a q D b h hh s (t'-s) (sub_pos.mpr (hst.trans ht')) f hf
  have h₂ := hr a q D b h hh t (t'-t) (sub_pos.mpr ht') _ hg
  have hshift := restart_of_ae D Hq hd hf hY hu he.symm (sub_pos.mpr ht') false 0
  have hd' : (fun r => d (t-s+r)) = fun r => signedSpeed b h (t+r) := by
    funext r
    unfold d
    rw [← add_assoc, add_sub_cancel]
  rw [hd', show t-s+(t'-t) = t'-s by ring] at hshift
  rw [add_sub_cancel] at h₁ h₂
  dsimp only at h₂
  rw [hshift] at h₂
  exact h₁.trans h₂.symm

/-- For solenoidal data the projected free term agrees in every
component. Consequently the forcing of the derivative series agrees
as a function of time, including its zero extension. -/
private theorem free_projected [Fact (1 ≤ ENNReal.ofReal q)]
    (D : Inputs K T P a q) (H : Laws K T P a q) (hf : Good (exterior K a) q f)
    (hg : g =ᵐ[dx (exterior K a)] f) (hP : Good (exterior K a) q (P a g))
    (j : Bool) (i : Fin 2) :
    free K T a q j i (P a g) = free K T a q j i f := by
  funext u
  by_cases hu : 0 < u
  · apply Lp.ext
    exact (free_ae D.stokes D.lower D.upper D.scale hP hu j i).trans
      ((H.projected u hu f g hf hg j i).trans
        (free_ae D.stokes D.lower D.upper D.scale hf hu j i).symm)
  · simp only [free, ite_eq_right hu]

/-- Projecting a solenoidal representative leaves the drifted velocity
unchanged. This follows from the autonomous projected law even if the
projection chooses a different spatial representative. -/
theorem flow_projected (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hr : LowRep K T P) (H : Laws K T P a q)
    (b : Bool) (hq : 1 < q) (hq' : q ≤ 2) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hf : Good (exterior K a) q f)
    (he : g =ᵐ[dx (exterior K a)] f) :
    flow T b a h t s (P a g) =ᵐ[dx (exterior K a)] flow T b a h t s f := by
  let := exponent_fact hq
  let D := L.inputs hs hp ha hq hq'
  obtain ⟨_,_,hQ⟩ := hp q hq
  obtain ⟨hm,hsol,_⟩ := hQ a ha g (hf.1.ae_eq he.symm)
  have hP : Good (exterior K a) q (P a g) := ⟨hm,hsol⟩
  have hfree := free_projected D H hf he hP
  have he₁ := hr a q D b h hh s (t-s) (sub_pos.mpr hst) (P a g) hP
  have he₂ := hr a q D b h hh s (t-s) (sub_pos.mpr hst) f hf
  simp only [add_sub_cancel, Inputs.reconstruct, Inputs.solution, hfree] at he₁ he₂
  exact he₁.trans he₂.symm

/-- The velocity part of Composition, separated from the stress part. -/
def Velocities (K : Set Plane) (T : Evolution) : Prop :=
  ∀ b q, 1 < q → Propagates K T (velocity T b) b q

theorem velocities (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hl : LowRep K T P) (H : LowLaws K T P)
    (S : VolterraTop.HighStokes K T P) (hh : VolterraTop.HighRep K T P)
    (ha : VolterraTop.Autonomous K T) : Velocities K T := by
  intro b q hq
  rcases le_or_gt q 2 with h|h
  · exact propagates hs hp L hl H b hq h
  · exact VolterraTop.propagates hs hp S hh ha b h

end Finn.VolterraRestart
