-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CurlFlow
public import Finn.EnergyBridge
public import Finn.EnergyVector
public import Finn.KernelExplicit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.WholeEnergy

open Vorticity FarSource Finn.Representation KernelSpace

/-! The whole-plane problem for the energy data in Lemma 9. The
equation, trace, and all the spatial and space-time bounds for the
corrected data are proved before applying the representation law. -/

def clipped (T : ℝ) (f : Stress) : Stress := (Ioo 0 T).indicator f

/-- Scalar curl equation, zero divergence and the initial trace for a
velocity on the plane. No reference to a body or localization is needed. -/
structure Data (T : ℝ) (h : Speed) (w : Flow) (c : Coefficients) : Prop where
  positive : 0 < T
  start : Start h
  fields : JointResult (Ioo 0 T) w c
  equation : ∀ f, ScalarTest (Ioo 0 T) f → Vanishes (CurlFlow.balance h w c f)
  trace : CurlFlow.curlContinuous (Icc 0 T) w
  velocity : ∀ s ∈ Icc 0 T, MemLp (w s) 2 volume ∧ Solenoidal univ (w s)
  bounded : (⨆ s ∈ Icc 0 T, eLpNorm (w s) 2 volume) < ⊤
  first : ∀ i, MemLp (Function.uncurry (c.first i)) 2 (FarSource.cylinder T)
  second : ∀ i j, MemLp (Function.uncurry (c.second i j)) 2 (FarSource.cylinder T)
  force : MemLp (Function.uncurry (clipped T c.force)) 2 volume
  support : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ i, tsupport (c.first i s) ⊆ Vorticity.annulus

/-- Remaining finite-time identification on the whole plane.
The fields in the integral have the same signs as in the curl equation.
No weighted estimate or initial norm comparison enters the statement. -/
def Law : Prop :=
  ∀ T h w c, Data T h w c → ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ y : Plane,
    w t y = EnergyVector.annularFlow h c Oseen.J t y +
      (Extension.propagated h (w 0) t y +
        potential h Oseen.divergence (clipped T c.force) t y)

variable {K : Set Plane} {P : EnergyData} {ζ ρ : Scalar} {S : ℝ≥0∞}
  {L : PlaneStreams 2 2} {b : Bogovskii 2}

theorem clip_eq (hK : Body K) (hp : P.Valid K) (hz : Mask ζ) :
    clipped P.T (cutForce ζ P.f) = Extension.forward (exterior K P.a) P.T ζ P.f := by
  funext s
  by_cases hs : s ∈ Ioo 0 P.T
  · rw [clipped, indicator_of_mem hs, forward_eq hz hK hp hs]
  funext y
  simp [clipped, Extension.forward, hs]

theorem vectorLaw (hK : Body K) (h : Law) : EnergyBridge.VectorLaw K L b Oseen.J := by
  intro ζ ρ S hS P hp ψ B c hr hj _ h₂ h₁
  let w := CurlFlow.corrected ζ ρ P.z ψ
  have hj' := CurlFlow.joint hj
  obtain ⟨_,hv,hb,ht,_⟩ := CurlFlow.energy hr hK hp
  have he : clipped P.T c.force = Extension.forward (exterior K P.a) P.T ζ P.f :=
    clip_eq hK hp hr.mask
  have hf : MemLp (Function.uncurry (clipped P.T c.force)) 2 volume := by
    rw [he]
    refine Extension.forward_memLp (Tested.measurable_exterior hK _)
      hr.mask.smooth.continuous.measurable ?_ hp.2.2.2.2.1
    exact fun y _ => (abs_of_nonneg (hr.mask.range y).1).trans_le (hr.mask.range y).2
  have hs : ∀ᵐ s ∂volume.restrict (Ioo 0 P.T), ∀ i, tsupport (c.first i s) ⊆ Vorticity.annulus := by
    filter_upwards [ae_restrict_of_ae hr.stress, ae_restrict_mem measurableSet_Ioo] with s hst hsi i
    exact ((hst hsi).first i).support
  have hd : Data P.T P.h w c :=
    ⟨hp.2.2.1,hp.2.1,hj',fun _ htest => CurlFlow.energy_product hr hK hp L.finite hS
      (fun _ hs => energy_potential L hK hp hs) hj' htest,ht,hv,hb,h₁,h₂,hf,hs⟩
  obtain ⟨q,hζ,hi,hm₀,hm₁,hrq⟩ := EnergyVector.exists_pieces
    (EnergyInitial.field P ζ ρ ψ) hK hp hr.toSystem hS Oseen.bounds
    hj.error hj.first hj.second Oseen.measurable_first Oseen.measurable_second
  have hparts : EnergyBridge.pieces P ζ ρ ψ q.V₀ q.V₁ = q := by
    cases q
    simp_all only [EnergyBridge.pieces]
  refine ⟨q.V₀,q.V₁,hm₀,hm₁,?_,?_⟩
  · rwa [hparts]
  filter_upwards [h _ _ _ _ hd, hrq.eq, ae_restrict_mem measurableSet_Ioo] with t hout hq hti
  filter_upwards [ae_restrict_of_ae hout, hq, ae_restrict_mem Biot.far_meas] with y hvel hy hyf
  change cutVelocity ζ P.z ψ t y - biot (q' ζ ρ P.z ψ t) y =
    EnergyVector.annularFlow P.h c Oseen.J t y +
      (Extension.propagated P.h (EnergyInitial.field P ζ ρ ψ) t y +
        potential P.h Oseen.divergence (clipped P.T c.force) t y) at hvel
  rw [hr.far t hti y hyf, he] at hvel
  change P.z t y = q.V₀ t y + (q.V₁ t y + (Extension.propagated P.h
    (EnergyInitial.field P ζ ρ ψ) t y + potential P.h Oseen.divergence
    (Extension.forward (exterior K P.a) P.T ζ P.f) t y))
  rw [hy.1,hy.2,add_comm (biot _ _)]
  exact sub_eq_iff_eq_add.mp hvel

theorem inputs (hK : Body K) (h : Law) (hl : L.Families) (hb : b.Families)
    (he : EnergyBridge.Heat Oseen.divergence) : EnergyBridge.Inputs K Oseen.divergence :=
  ⟨he,2816,Oseen.J,L,b,rfl,Oseen.bounds,hl,hb,vectorLaw hK h⟩

end Finn.WholeEnergy
