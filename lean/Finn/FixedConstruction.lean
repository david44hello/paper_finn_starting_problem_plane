-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FixedDomain
public import Finn.VolterraBuild
public import Finn.VolterraRestartBridge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FixedDomain

open Window VolterraSelect

/-- Only the one-body zero-speed velocity and projection are supplied
here, together with the family of zero-speed stress actions. The actions
at nonzero speed are defined by the convergent series. -/
structure Data where
  stokes : Semigroup
  project : Field → Field
  stress : ℝ → ℝ → ℝ → Force → Field

namespace Data

variable {K : Set Plane} (D : Data)

def projection : Projection :=
  fun a f => pull a⁻¹ (D.project (pull a f))

def stokesAt (a t : ℝ) (f : Field) : Field :=
  pull a⁻¹ (D.stokes (t/a^2) (pull a f))

def raw : Evolution where
  forward a _ t s := D.stokesAt a (t-s)
  adjoint a _ t s := D.stokesAt a (t-s)
  projected a _ t s f := D.stokesAt a (t-s) (D.projection a f)
  divergence a _ := D.stress a

def evolution (K : Set Plane) := build K D.raw D.projection

theorem lag (K : Set Plane) : Lag K D.raw := by
  intro a _ s t _ q _ f _
  simp [raw]

theorem stokesScaling (K : Set Plane) :
    StokesScaling K (D.evolution K) D.stokes := by
  intro a ha s t _ q _ f _ _ y _
  rw [evolution,zero_run]
  simp only [pull,raw,stokesAt,inv_smul_smul₀ ha.1.ne']

theorem projectionScaling (hK : Body K)
    (hQ : ∀ p : ℝ, 1 < p → ∀ f, MemLp f (ENNReal.ofReal p) (dx Kᶜ) →
      Solenoidal Kᶜ (D.project f)) :
    ProjectionScaling K D.projection D.project := by
  intro a ha p hp f hf
  have hq := hQ p hp _ (pull_memLp (normScaling K) ha.1 hp hf)
  let A := (fun y : Plane => a • y) '' K
  have hc : IsCompact A := hK.2.2.1.image (by fun_prop)
  have he : exterior A a⁻¹ = Kᶜ := by
    simp only [exterior, A, image_image, inv_smul_smul₀ ha.1.ne', image_id']
  have hq' : Solenoidal (exterior A a⁻¹) (D.project (pull a f)) := by rwa [he]
  refine ⟨SpatialScale.solenoidal_dilate_compact A hc _ (inv_pos.mpr ha.1) hq', ?_⟩
  filter_upwards with y
  simp only [pull,projection,inv_smul_smul₀ ha.1.ne']

theorem projectionLaws (K : Set Plane) (hs : Stokes K (D.evolution K))
    (hp : Helmholtz K D.projection)
    (H : VolterraSelect.Compatible K D.raw D.projection)
    (L : VolterraRestart.LowLaws K (D.evolution K) D.projection) :
    Finn.Tested.ProjectionLaws K (D.evolution K) D.projection := by
  intro a ha h hh s t hst Ω
  refine ⟨?_, fun _ _ => EventuallyEq.rfl⟩
  intro g hg hd
  have hf : VolterraSpace.Good Ω 2 g := by
    simpa only [VolterraSpace.Good, Datum, ENNReal.ofReal_ofNat] using
      Geometry.datum_of_smoothTest hg hd
  have l : VolterraBridge.LowStokes K (D.evolution K) D.projection := by
    have e : base (D.evolution K) = base D.raw := base_eq _ _ _
    have H' : VolterraBridge.LowStokes K (base (D.evolution K)) D.projection := by
      rw [e]
      exact ⟨H.lag.linear,H.lag.orbit,H.lag.lag⟩
    exact ⟨H'.linear,H'.orbit,H'.lag⟩
  simpa only [flow, ite_true, neg_neg] using
    VolterraRestart.flow_projected hs hp l (low H (D.lag K))
      (L a ha 2 (by norm_num) le_rfl) true (by norm_num) le_rfl ha hh (neg_lt_neg hst)
      hf (g := g) EventuallyEq.rfl

end Data
end Finn.FixedDomain
