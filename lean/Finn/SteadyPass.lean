-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SteadyWeak
public import Finn.TraceLimit
public import Finn.Holder

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SteadyPass

open TranslateLimit
open scoped ContDiff

/-! The trace is taken on the same continuous representatives as the
limit. Only the interior elliptic regularity and pressure recovery in
the stationary weak problem are needed to get a classical equation. -/

def BoundaryTrace (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), TraceLimit.SpatialTrace (exterior K a)

def Elliptic (K : Set Plane) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ U : Field,
    let Ω := exterior K a
    BoundedContinuous Ω U → Solenoidal Ω (U + E) → SteadyWeak.Equation Ω U →
    ContDiffOn ℝ ∞ U Ω ∧
      ∃ π : Plane → ℝ, ContDiffOn ℝ ∞ π Ω ∧ ∀ y ∈ Ω, divV U y = 0 ∧
        ∀ i, Dx 0 U y i - lap U y i +
          (∑ j, Dx j (fun z => tensor U U z j) y i) + Dx i π y = 0

variable {K : Set Plane} {E : Field} {T : Evolution} {P : Window.Projection}

theorem identify (hm : FarBridge.MomentumLaw K T E) (hel : Elliptic K E)
    (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (1/4)) (u : Flow) (hu : Entire K T E a u)
    (hb : BoundedContinuous (exterior K a) (u 0))
    (htr : ∀ y ∈ frontier (exterior K a), u 0 y = -e₁)
    (hdecay : Tendsto (u 0) (comap radius atTop) (𝓝 0))
    (he : ∀ t, u t =ᵐ[dx (exterior K a)] u 0) :
    SmoothStationary (exterior K a) (u 0) := by
  have hs := hu.1.2.2.2.2.2.1 0 (mem_univ _)
  change Solenoidal (exterior K a) (u 0 + ((1:ℝ) * 1) • E) at hs
  rw [one_mul, one_smul] at hs
  obtain ⟨hc,hp⟩ := hel a ha _ hb hs (SteadyWeak.stationary hm hu he)
  exact ⟨hc,hb.1,htr,hdecay,hp⟩

theorem compactness (hK : Body K) (hE : Lift E) (htr : BoundaryTrace K)
    (hreg : LateHolder K E) (hclose : MildClosure K T E) :
    BoundaryCompactness K T E := by
  intro a ha h hh v hv M hM hX t _ ht
  obtain ⟨V,hV⟩ := hreg a ha h hh v hv (hX.trans_lt ENNReal.ofReal_lt_top)
  have hf := Far.far_subset_exterior hK ha
  obtain ⟨σ,w,u,hσ,p⟩ := profiles hV (Tested.measurable_exterior hK a) hf hM hX t ht
  exact ⟨σ,u,fun n => w n 0,hσ,
    p.entire ha hE hh hv (hclose a ha h hh v hv M hM hX _ _ _ p), p.boundedContinuous 0,
    TraceLimit.noSlip_of_trace hK ha (htr a ha) hE hh hv p, TraceLimit.limit_decay hf p 0,
    p.zero_rep,p.sizeLimit,p.localSlice 0⟩

end Finn.SteadyPass
