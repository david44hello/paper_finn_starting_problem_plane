-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyOrder
public import Finn.EnergyVectorLaw
public import Finn.FarSourceProduct

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.EnergyBridge

open Finn.Representation Vorticity FarSource Extension

/-! Lemma 9. Reduce the representation to the finite-interval vector
equation with actual coefficients. The initial norm, both pointwise
bounds, and the change of order of the exceptional sets are proved. -/

def pieces (P : EnergyData) (ζ ρ : Scalar) (ψ : ℝ → Scalar) (v w : Flow) : Pieces :=
  ⟨ζ, EnergyInitial.field P ζ ρ ψ, v, w⟩

def Decomposition (K : Set Plane) (P : EnergyData) (ζ ρ : Scalar) (ψ : ℝ → Scalar)
    (B : Flow) (J : Kernels) : Prop :=
  ∃ v w : Flow, Measurable (Function.uncurry v) ∧ Measurable (Function.uncurry w) ∧
    EnergyVector.Formula P (pieces P ζ ρ ψ v w) ζ ρ ψ B J ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ∀ᵐ y ∂dx far,
      EnergyOrder.SplitAt K J.divergence P (pieces P ζ ρ ψ v w) t y

def VectorLaw (K : Set Plane) (L : PlaneStreams 2 2) (b : Bogovskii 2) (J : Kernels) : Prop :=
  ∀ ζ ρ : Scalar, ∀ S : ℝ≥0∞, S < ⊤ → ∀ P : EnergyData, P.Valid K →
    let ψ := energyStream L K P
    let B := FarSource.primitive b ζ ρ P.h P.z P.f
    let c := coefficients ζ ρ P.h P.z P.f ψ B
    EnergyResult K P ζ ρ ψ B L.cost S →
    JointResult (Ioo 0 P.T) (cutVelocity ζ P.z ψ) c →
    Datum univ (EnergyInitial.field P ζ ρ ψ) →
    (∀ i j, MemLp (Function.uncurry (c.second i j)) 2 (FarSource.cylinder P.T)) →
    (∀ i, MemLp (Function.uncurry (c.first i)) 2 (FarSource.cylinder P.T)) →
    Decomposition K P ζ ρ ψ B J

structure Heat (L : HeatKernel) : Prop where
  balance : ∀ u, MemLp u 2 volume → HeatBalance u
  projected : ∀ u, Datum univ u → ProjectedGradient L u

def Inputs (K : Set Plane) (L : HeatKernel) : Prop :=
  Heat L ∧ ∃ (A : ℝ≥0∞) (J : Kernels) (D : PlaneStreams 2 2) (b : Bogovskii 2),
    J.divergence = L ∧ J.Bounds A ∧ D.Families ∧ b.Families ∧ VectorLaw K D b J

variable {K : Set Plane} {P : EnergyData} {L : HeatKernel} {ζ ρ : Scalar}
  {J : Kernels} {S A : ℝ≥0∞} {D : PlaneStreams 2 2} {b : Bogovskii 2}

theorem apply_law (hK : Body K) (hp : P.Valid K) (hj : J.Bounds A)
    (hm : Measurable (Function.uncurry J.divergence)) (he : Heat J.divergence)
    (hd : D.Families) (hb : b.Families) (hv : VectorLaw K D b J) (hS : S < ⊤)
    (hr : EnergyResult K P ζ ρ (energyStream D K P) (FarSource.primitive b ζ ρ P.h P.z P.f)
      D.cost S) :
    ∃ q : Pieces, q.Cutoff K J.divergence P (EnergyInitial.constant ζ D.cost S) ∧
      q.Pointwise K P (A * EnergyPoint.cost S).toReal ∧ HeatBalance q.initial ∧
      ProjectedGradient J.divergence q.initial := by
  have hf := hr.joint_fields hK hp hd hb
  obtain ⟨_,h₂,h₁⟩ := hr.profiles.product hp hS hf
  have hi := EnergyInitial.datum hK hp (energy_potential D hK hp
    (left_mem_Icc.mpr hp.2.2.1.le)) hr
  obtain ⟨v,w,hmv,hmw,hfml,hs⟩ := hv ζ ρ S hS P hp hr hf hi
    (fun i j => (h₂ i j).mem) (fun i => (h₁ i).mem)
  have hmem := EnergyInitial.mem hr
  have hz := hr.mask.smooth.continuous.measurable
  have hpoint := (hfml.timeFormula hj hr.toSystem).pointwise hr.toSystem hK hp hmv hmw hS hj.finite
  refine ⟨pieces P ζ ρ (energyStream D K P) v w,⟨hz,?_,hmem,EnergyInitial.bound hr hS,hmv,hmw,
    EnergyOrder.reverse hK hp hm hz hmem hmv hmw hs⟩,hpoint,
    he.balance _ hmem,he.projected _ hi⟩
  intro y _
  exact (abs_of_nonneg (hr.mask.range y).1).trans_le (hr.mask.range y).2

theorem estimates (hK : Body K) (hm : Measurable (Function.uncurry L)) (hi : Inputs K L) :
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧
      ∀ P : EnergyData, P.Valid K → ∃ q : Pieces, q.Cutoff K L P M ∧
        q.Pointwise K P N ∧ HeatBalance q.initial ∧ ProjectedGradient L q.initial := by
  obtain ⟨he,A,J,D,b,rfl,hj,hd,hb,hv⟩ := hi
  obtain ⟨ζ,ρ,C,_,hr⟩ := FarSource.energy D b
  refine ⟨EnergyInitial.constant ζ D.cost (ENNReal.ofReal C),
    (A * EnergyPoint.cost (ENNReal.ofReal C)).toReal,
    ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,?_⟩
  intro P hp
  exact apply_law hK hp hj hm he hd hb hv ENNReal.ofReal_lt_top (hr hK hp)

end Finn.EnergyBridge
