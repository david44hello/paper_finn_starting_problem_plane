-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraDerivative

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraBridge

open Window VolterraSpace
variable {Ω K : Set Plane} {T : Evolution} {P : Projection}
  {v w f g : Field} {q a t k : ℝ} {h d : Speed} {b : Bool}

/-- Only zero-speed measurability and linearity enter the definition
of the low-exponent integral operators. -/
structure LowStokes (K : Set Plane) (T : Evolution) (P : Projection) : Prop where
  linear : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ q, 1 < q → q ≤ 2 →
    ∀ [Fact (1 ≤ ENNReal.ofReal q)], ∀ j i t, 0 < t →
      IsLinearMap ℝ (projected K T P a q j i t)
  orbit : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ q, 1 < q → q ≤ 2 →
    ∀ [Fact (1 ≤ ENNReal.ofReal q)], ∀ j i f, Good (exterior K a) q f →
      StronglyMeasurable (free K T a q j i f)
  lag : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ q, 1 < q → q ≤ 2 →
    ∀ s t, s < t → ∀ f g : Field, MemLp f (ENNReal.ofReal q) (dx (exterior K a)) →
    f =ᵐ[dx (exterior K a)] g → ∀ j i,
    component j i (T.forward a 0 (t-s) 0 (P a f)) =ᵐ[dx (exterior K a)]
      component j i (T.forward a 0 t s (P a g))

theorem LowStokes.inputs (L : LowStokes K T P) (hs : Stokes K T) (hp : Helmholtz K P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hq : 1 < q) (hr : q ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal q)] : Inputs K T P a q :=
  ⟨ha,hq,hr,hs,hp,L.linear a ha q hq hr,L.orbit a ha q hq hr⟩

/-- Compatibility of the representatives with the series construction.
Only velocities are identified here, at each scale and exponent.
No gradients, integrals, or bounds are included. -/
def LowRep (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ (a q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q),
    ∀ (b : Bool) h, MeasurableSpeed h → ∀ s t : ℝ, 0 < t →
    ∀ f, Good (exterior K a) q f →
    let d := fun u => signedSpeed b h (s+u)
    flow T b a h (s+t) s f =ᵐ[dx (exterior K a)]
      D.reconstruct d f (D.solution d f) false 0 t

variable {s : ℝ}

theorem component_eq (hK : Body K) (hi : Interior K T) (hr : LowRep K T P)
    [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)
    (hh : MeasurableSpeed h) (b : Bool) (s : ℝ) (ht : 0 < t)
    (hf : Good (exterior K a) q f) (j : Bool) (i : Fin 2) :
    let d := fun u => signedSpeed b h (s+u)
    component j i (flow T b a h (s+t) s f) =ᵐ[dx (exterior K a)]
      D.reconstruct d f (D.solution d f) j i t := by
  intro d
  have hv := hr a q D b h hh s t ht f hf
  cases j
  · exact hv
  · have hd := signed_drift hh b s
    exact derivative D hK hi hd hf (D.solution_spec hd hf).1 ht
      (hi b a D.scale h hh s (s+t) (lt_add_of_pos_right s ht) q D.lower D.upper f hf) hv i

theorem first_eq (hK : Body K) (hi : Interior K T) (hr : LowRep K T P)
    [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)
    (hh : MeasurableSpeed h) (b : Bool) (s : ℝ) (ht : 0 < t)
    (hf : Good (exterior K a) q f) :
    let d := fun u => signedSpeed b h (s+u)
    ⇑(D.solution d f t) =ᵐ[dx (exterior K a)] Dx 0 (flow T b a h (s+t) s f) := by
  intro d
  rw [D.first_eq (D.solution_spec (signed_drift hh b s) hf).1 ht]
  exact (component_eq hK hi hr D hh b s ht hf true 0).symm

/-- Both components are bounded directly by the convergent series.
The conclusion includes the endpoint t = k and every positive lag. -/
theorem weighted (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P) :
    WeightedGradient K T := by
  intro b k hk q hq hq' a ha h hh s f hf
  let := exponent_fact hq
  have D := L.inputs hs hp ha hq hq'
  have hd := signed_drift hh b s
  have hY := (D.solution_spec hd hf).1
  obtain ⟨M,hM,hb⟩ := D.reconstruct_weighted hd hf hY hk true
  refine ⟨M+M, ENNReal.add_lt_top.mpr ⟨hM,hM⟩, ?_⟩
  intro t ht
  have hc (i : Fin 2) : ENNReal.ofReal (t ^ (1/2:ℝ)) *
      eLpNorm (Dx i (flow T b a h (s+t) s f)) (ENNReal.ofReal q) (dx (exterior K a)) ≤ M := by
    have he := component_eq hK hi hr D hh b s ht.1 hf true i
    have hb' := hb i t ht
    rw [Lp.eNorm_def, ← eLpNorm_congr_ae he] at hb'
    exact hb'
  refine le_trans (mul_le_mul_right (grad_norm_le _ _ (exponent_fact hq).out) _) ?_
  rw [mul_add]
  exact add_le_add (hc 0) (hc 1)

end Finn.VolterraBridge
