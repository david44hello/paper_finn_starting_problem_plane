-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ClassicalData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ClassicalOff

open Window VolterraSpace

variable {K : Set Plane} {D : FixedDomain.Data}

/-- Both orientations of the raw flow use the same positive lag. -/
private theorem flow_raw (b : Bool) (a : ℝ) (h : Speed) (t s : ℝ) :
    flow D.raw b a h t s = D.stokesAt a (t-s) := by
  simp only [flow, FixedDomain.Data.raw, neg_sub_neg, ite_self]

theorem low (hs : Stokes K D.raw) : Low K D.raw := by
  intro b k _ q hq r hqr hr
  obtain ⟨C, hC, hb⟩ := hs.1 false q hq r hqr hr
  refine ⟨C, hC, ?_⟩
  intro a ha h _ s t ht f hf
  simp only [velocity, flow_raw]
  exact hb a ha s t (sub_pos.mp ht.1) f hf.1 hf.2

theorem lowGradient (hs : Stokes K D.raw) : LowGradient K D.raw := by
  intro k _ q hq r hqr hr
  obtain ⟨C, hC, hb⟩ := hs.1 true q hq r hqr hr
  refine ⟨C, hC, ?_⟩
  intro a ha h _ s t ht f hf hsol
  exact hb a ha s t (sub_pos.mp ht.1) f hf hsol

/-- The lag law identifies the action on a field with the linear operator
on its Lᵖ class, for the velocity and each derivative separately. -/
theorem projectedSub (L : VolterraBridge.LowStokes K D.raw D.projection)
    (hs : Stokes K D.raw) (hp : Helmholtz K D.projection) :
    DuhamelOff.ProjectedSub K D.raw D.projection := by
  intro a ha h _ s t hst p hp₁ hp₂ u v Ω hu hv
  let := exponent_fact hp₁
  let A := L.inputs hs hp ha hp₁ hp₂
  have hsub (j : Bool) (i : Fin 2) :
      component j i (D.stokesAt a (t-s) (D.projection a (u - v))) =ᵐ[dx Ω]
        component j i (D.stokesAt a (t-s) (D.projection a u)) -
        component j i (D.stokesAt a (t-s) (D.projection a v)) := by
    have he (w : Field) (hw : MemLp w (ENNReal.ofReal p) (dx Ω)) :
        component j i (D.stokesAt a (t-s) (D.projection a w)) =ᵐ[dx Ω]
          ⇑(A.op j i (t-s) (hw.toLp w)) :=
      ((A.op_ae (sub_pos.mpr hst) j i (hw.toLp w)).trans
        (L.lag a ha p hp₁ hp₂ s t hst _ _ (Lp.memLp _) hw.coeFn_toLp j i)).symm
    have hd := he _ (hu.sub hv)
    rw [MemLp.toLp_sub hu hv, map_sub] at hd
    exact hd.trans ((Lp.coeFn_sub _ _).trans ((he u hu).symm.sub (he v hv).symm))
  refine ⟨fun b => ?_, fun i => hsub true i⟩
  simp only [flow_raw, neg_sub_neg]
  exact hsub false 0

/-- Extend the diagonal velocity and stress identities to all finite
exponents 2 ≤ q ≤ r using the fixed Stokes estimates on the test side. -/
theorem duality (H : ClassicalData.Fixed K D) (hs : Window.Stokes K D.raw)
    (hp : Window.Helmholtz K D.projection)
    (hd : DuhamelOff.Diagonal K D.raw D.projection) :
    Window.Duality K D.raw D.projection :=
  DuhamelOff.duality_of_low hp (low hs) (lowGradient hs) (projectedSub H.low hs hp) hd

end Finn.ClassicalOff
