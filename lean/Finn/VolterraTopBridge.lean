-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraTopEndpoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraTop
open Window

/-! Section 2, high exponents. The construction is available without a
pre-existing evolution with drift. For an evolution supplied separately,
only agreement of velocities is required to transfer its high formula. -/

variable {K : Set Plane} {T : Evolution} {P : Projection} {a s t q k : ℝ}
  {f : Field} {h d : Speed}

namespace Inputs

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)

/-- The velocity at elapsed time t. On the initial slice take the datum
itself, and on positive slices use a representative of the Neumann sum. -/
def profile (d : Speed) (f : Field) : Flow :=
  fun t => if t = 0 then f else ⇑(D.solution d f t)

theorem profile_initial (d : Speed) (f : Field) : D.profile d f 0 = f := ite_eq_left rfl

theorem profile_ae (d : Speed) (f : Field) (t : ℝ) (ht : 0 < t) :
    ⇑(D.solution d f t) =ᵐ[dx (exterior K a)] D.profile d f t := by
  rw [profile, ite_eq_right ht.ne']

/-- A field version of the high-exponent construction, including the
constraint, both memberships and the integral identity at every t > 0. -/
theorem profile_spec (hd : Drift d) (hf : Good (exterior K a) q f) (ht : 0 < t) :
    let V := D.profile d f
    let Ω := exterior K a
    Good Ω q (V t) ∧ MemLp (V t) ⊤ (dx Ω) ∧
      Window.Tested Ω 1 t (V t) (T.forward a 0 t 0 f) (fun u => d (t-u))
        (fun u => T.divergence a 0 t (t-u) (column (V (t-u)))) := by
  have hv := (D.solution_spec hd hf).1
  exact ⟨D.good hf hv (D.profile_ae d f) ht, D.mem_top hd hf hv (D.profile_ae d f) ht,
    D.tested hd hf hv (D.profile_ae d f) ht⟩

theorem profile_weighted (hd : Drift d) (hf : Good (exterior K a) q f) (hk : 0 < k) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Ioc 0 k, ENNReal.ofReal (t ^ (1/2:ℝ)) *
      eLpNorm (D.profile d f t) (ENNReal.ofReal q) (dx (exterior K a)) ≤ M := by
  obtain ⟨M, hM, h⟩ := D.weighted (D.solution_spec hd hf).1 hk
  refine ⟨M, hM, ?_⟩
  intro t ht
  rw [← eLpNorm_congr_ae (D.profile_ae d f t ht.1)]
  exact h t ht

end Inputs

/-- Additional classical Stokes properties. Composition and duality here
are exclusively for the speed-independent auxiliary family. -/
structure HighStokes (K : Set Plane) (T : Evolution) (P : Projection) : Prop where
  composition : Composition K (frozen T)
  duality : Duality K (frozen T) P
  orbit : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ q : ℝ, 2 < q → ∀ [Fact (1 ≤ ENNReal.ofReal q)],
    ∀ f, Good (exterior K a) q f → StronglyMeasurable (free K T a q f)
  columns : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ q : ℝ, 2 < q → ∀ [Fact (1 ≤ ENNReal.ofReal q)],
    ∀ x, StronglyMeasurable (fun p : ℝ × ℝ => columnOp K T a q p.1 p.2 x)

theorem HighStokes.laws (H : HighStokes K T P) (hs : Stokes K T) (hp : Helmholtz K P) :
    Laws K T P := ⟨hs, hp, H.composition, H.duality⟩

theorem HighStokes.inputs (H : HighStokes K T P) (hs : Stokes K T) (hp : Helmholtz K P)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    Inputs K T P a q :=
  ⟨ha, hq, H.laws hs hp, H.orbit a ha q hq, H.columns a ha q hq⟩

/-- Compatibility at the level of velocity representatives alone.
The two directions use opposite signs and the adjoint clock is reflected. -/
def HighRep (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ (a q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q),
    ∀ (b : Bool) h, MeasurableSpeed h → ∀ s t : ℝ, 0 < t → ∀ f, Good (exterior K a) q f →
    flow T b a h (s+t) s f =ᵐ[dx (exterior K a)]
      D.solution (fun u => signedSpeed b h (s+u)) f t

/-- The second conjunct of Window.Formulas, including the time
integrability assertion for every L¹ test in Window.Tested. -/
theorem tested_high (hs : Stokes K T) (hp : Helmholtz K P)
    (H : HighStokes K T P) (hr : HighRep K T P)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h) (b : Bool) (s : ℝ)
    (ht : 0 < t) (hq : 2 < q) (hf : Good (exterior K a) q f) :
    let V := fun r => flow T b a h (s+r) s f
    Window.Tested (exterior K a) 1 t (V t) (T.forward a 0 t 0 f)
      (fun u => signedSpeed b h (s+t-u))
      (fun u => T.divergence a 0 t (t-u) (column (V (t-u)))) := by
  let := exponent_fact (one_lt_two.trans hq)
  have D := H.inputs hs hp ha hq
  have hd := signed_drift hh b s
  have hv := (D.solution_spec hd hf).1
  simpa only [add_sub_assoc] using D.tested hd hf hv
    (V := fun r => flow T b a h (s+r) s f)
    (fun r hpos => (hr a q D b h hh s r hpos f hf).symm) ht

/-- The velocity estimates, independent of a and the speed, for all
finite windows. This statement uses no drifted duality or composition. -/
theorem high_bounds (hs : Stokes K T) (hp : Helmholtz K P)
    (H : HighStokes K T P) (hr : HighRep K T P) (hk : 0 < k) (hq : 2 < q) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ b a, a ∈ Ioc (0 : ℝ) (1/4) →
      ∀ h, MeasurableSpeed h → ∀ s t : ℝ, t-s ∈ Ioc 0 k →
      ∀ f, Good (exterior K a) q f →
      let Ω := exterior K a
      let w := flow T b a h t s f
      Good Ω q w ∧ MemLp w ⊤ (dx Ω) ∧
      eLpNorm w (ENNReal.ofReal q) (dx Ω) ≤
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal q) (dx Ω) ∧
      eLpNorm w ⊤ (dx Ω) ≤ ENNReal.ofReal (B * decay (t-s) q ⊤ 0) *
        eLpNorm f (ENNReal.ofReal q) (dx Ω) := by
  let := exponent_fact (one_lt_two.trans hq)
  obtain ⟨A, ha, hA⟩ := Inputs.solution_bound (H.laws hs hp) hq hk
  obtain ⟨B, hb, hB⟩ := Inputs.endpoint (H.laws hs hp) hq hk
  refine ⟨A, B, ha, hb, ?_⟩
  intro b a has h hh s t ht f hf
  have D := H.inputs hs hp has hq
  have hd := signed_drift hh b s
  have hv := (D.solution_spec hd hf).1
  let V := fun r => flow T b a h (s+r) s f
  have he (r : ℝ) (hpos : 0 < r) :
      ⇑(D.solution (fun u => signedSpeed b h (s+u)) f r) =ᵐ[dx (exterior K a)] V r :=
    (hr a q D b h hh s r hpos f hf).symm
  have hqv := hA D hd hf hv _ ht
  rw [Lp.eNorm_def, eLpNorm_congr_ae (he _ ht.1)] at hqv
  have hgood := D.good hf hv he ht.1
  have hm := D.mem_top hd hf hv he ht.1
  have htop := (hB D hd hf hv he _ ht).2
  simp only [V, add_sub_cancel] at hgood hm hqv htop
  exact ⟨hgood, hm, hqv, htop⟩

end Finn.VolterraTop
