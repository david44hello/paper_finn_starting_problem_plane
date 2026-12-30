-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ExtensionBalance
public import Finn.ExtensionProjection
public import Finn.Poincare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

open KernelSpace DiscBounds

/-! ## Lemma 9. From the cutoff formulas to Split.Representation

The hypotheses keep the localized terms, the initial cutoff field, the
heat identity and the identification of the whole-space output separate.
No L² estimate on the extended stress is assumed.
-/

/-- Data from localization. V₀ is the correction with radial decay and
V₁ is the annular contribution of the two derivative orders. -/
structure Pieces where
  ζ : Plane → ℝ
  initial : Field
  V₀ : Flow
  V₁ : Flow

namespace Pieces

variable (q : Pieces) (K : Set Plane) (L : HeatKernel) (P : EnergyData)

/-- The explicit stress to be used in Lemma 8. -/
def G : Stress := source (exterior K P.a) P.T q.ζ P.f q.initial

/-- The free initial field plus the projected force from positive times. -/
def V₂ (t : ℝ) (y : Plane) : Vec :=
  propagated P.h q.initial t y +
    potential P.h L (forward (exterior K P.a) P.T q.ζ P.f) t y

/-- Remaining localization input from the cutoff and mean correction.
B is an operator bound on the initial field in L². -/
structure Cutoff (B : ℝ) : Prop where
  measurable : Measurable q.ζ
  bounded : ∀ y ∈ exterior K P.a, |q.ζ y| ≤ 1
  initial_mem : MemLp q.initial 2 volume
  initial_bound : eLpNorm q.initial 2 volume ≤
    ENNReal.ofReal B * eLpNorm P.z₀ 2 (dx (exterior K P.a))
  measurable₀ : Measurable (Function.uncurry q.V₀)
  measurable₁ : Measurable (Function.uncurry q.V₁)
  split : ∀ᵐ y ∂dx far, ∀ᵐ t ∂volume.restrict (Ioo 0 P.T),
    P.z t y = q.V₀ t y + (q.V₁ t y + q.V₂ K L P t y)

/-- The two pointwise estimates before applying Young in time. The force
contributes to the annular term only, since the regular part is in V₂. -/
def Pointwise (C : ℝ) : Prop :=
  ∀ᵐ y ∂dx far, ∀ᵐ t ∂volume.restrict (Ioo 0 P.T),
    ‖q.V₀ t y‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal ((radius y ^ 2)⁻¹) * annulusNorm K P t ∧
    ‖q.V₁ t y‖ₑ ≤ ENNReal.ofReal C * causal (kernel y) (profile K P) t

/-- Explicit local estimates at fixed y, before integrating any spatial
weight. The size is β + Q. -/
def LocalBounds (C : ℝ) : Prop :=
  ∀ᵐ y ∂dx far,
    timeNorm q.V₀ P.T y ≤ ENNReal.ofReal C * Split.size K P *
      ENNReal.ofReal ((radius y ^ 2)⁻¹) ∧
    timeNorm q.V₁ P.T y ≤ ENNReal.ofReal C * Split.size K P *
      (Far.annularKernel 0 y + Far.annularKernel 1 y)

/-- The identification of V₂ with the full-past potential. This is a
separate analytical input, beyond the estimate for the extended stress. -/
def Output : Prop :=
  ∀ᵐ y ∂dx far, ∀ᵐ t ∂volume.restrict (Ioo 0 P.T),
    q.V₂ K L P t y = potential P.h L (q.G K P) t y

variable {q K L P} {B C D : ℝ}

theorem Cutoff.localBounds (h : q.Cutoff K L P B) (hP : P.Valid K)
    (hp : q.Pointwise K P C) : q.LocalBounds K P C := by
  filter_upwards [hp] with y hy
  exact ⟨radial_le h.measurable₀ (hy.mono fun _ ht => ht.1),
    annular_le hP h.measurable₁ (hy.mono fun _ ht => ht.2)⟩

theorem LocalBounds.majorant (h : q.LocalBounds K P C) (hCD : C ≤ D) :
    ∀ᵐ y ∂dx far, timeNorm (q.V₀ + q.V₁) P.T y ≤ Far.majorant D (Split.size K P) 0 y := by
  filter_upwards [h] with y hy
  have htri : timeNorm (q.V₀ + q.V₁) P.T y ≤ timeNorm q.V₀ P.T y + timeNorm q.V₁ P.T y :=
    eLpNorm_add_le (f := fun t => q.V₀ t y) (g := fun t => q.V₁ t y) (by norm_num)
  refine (htri.trans (add_le_add hy.1 hy.2)).trans ?_
  rw [← mul_add, Far.majorant, mul_zero, zero_mul, add_zero, add_assoc]
  exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCD) _) _

theorem Cutoff.eq_add_potential (h : q.Cutoff K L P B) (ho : q.Output K L P) :
    ∀ᵐ y ∂dx far, (fun t => P.z t y) =ᵐ[volume.restrict (Ioo 0 P.T)]
      fun t => (q.V₀ + q.V₁) t y + potential P.h L (q.G K P) t y := by
  filter_upwards [h.split, ho] with y hz hout
  filter_upwards [hz, hout] with t ht he
  exact ht.trans (by rw [he, ← add_assoc]; rfl)

private theorem measurable_exterior (hK : Body K) (a : ℝ) : MeasurableSet (exterior K a) := by
  have hs : Continuous (fun y : Plane => a • y) := by fun_prop
  exact (hK.2.2.1.image hs).isClosed.measurableSet.compl

theorem Cutoff.forward_memLp (h : q.Cutoff K L P B) (hK : Body K) (hP : P.Valid K) :
    MemLp (Function.uncurry (forward (exterior K P.a) P.T q.ζ P.f)) 2 volume :=
  Extension.forward_memLp (measurable_exterior hK _) h.measurable h.bounded hP.2.2.2.2.1

theorem Cutoff.source_bound (h : q.Cutoff K L P B) (hK : Body K) (hP : P.Valid K)
    (he : HeatEnergy q.initial) (hB : 0 ≤ B) (hD : 2 * B ^ 2 ≤ D) (h1 : 1 ≤ D) :
    MemLp (Function.uncurry (q.G K P)) 2 volume ∧
    eLpNorm (Function.uncurry (q.G K P)) 2 volume ^ 2 ≤ ENNReal.ofReal D * Split.budget K P := by
  exact Extension.source_bound (measurable_exterior hK _) hP h.measurable h.bounded
    h.initial_mem he hB h.initial_bound hD h1

/-- Both terms in the output comparison have genuine space-time
potentials, with integrable inner and outer integrands almost everywhere. -/
theorem Cutoff.potentials {A : ℝ} (h : q.Cutoff K L P B) (hK : Body K) (hP : P.Valid K)
    (hA : 0 ≤ A) (hL : ProjectedKernelBound L A) (hB : 0 ≤ B) (he : HeatEnergy q.initial) :
    ExistsPotential P.h L (forward (exterior K P.a) P.T q.ζ P.f) ∧
    ExistsPotential P.h L (q.G K P) ∧
    ∀ n : ℕ, ExistsPotential P.h L (truncate (q.G K P) n) := by
  have hf := h.forward_memLp hK hP
  have hG := (h.source_bound hK hP he hB (le_max_left _ _) (le_max_right _ _)).1
  obtain ⟨_, _, h₈⟩ := lemma8_eLpNorm A hA
  have hpot := h₈ P.h hP.2.1 L hL
  exact ⟨(hpot _ hf).1, (hpot _ hG).1, fun n => (hpot _ (truncate_memLp hG n)).1⟩

end Pieces

/-- Uniform analytic inputs with separate initial and local coefficients. -/
def Inputs (K : Set Plane) (L : HeatKernel) (B C : ℝ) : Prop :=
  ∀ P : EnergyData, P.Valid K → ∃ q : Pieces, q.Cutoff K L P B ∧
    q.LocalBounds K P C ∧ HeatEnergy q.initial ∧ q.Output K L P

variable {K : Set Plane} {L : HeatKernel} {A B C D E : ℝ}

/-- An alternative set of inputs taken *before* the time estimates and
the passage from −n to the full past. -/
def FiniteInputs (K : Set Plane) (L : HeatKernel) (B C : ℝ) : Prop :=
  ∀ P : EnergyData, P.Valid K → ∃ q : Pieces, q.Cutoff K L P B ∧
    q.Pointwise K P C ∧ HeatBalance q.initial ∧
    PastFormula P.h L q.initial P.T

theorem FiniteInputs.inputs (hf : FiniteInputs K L B C) (hK : Body K)
    (hA : 0 ≤ A) (hL : ProjectedKernelBound L A) (hB : 0 ≤ B) : Inputs K L B C := by
  intro P hP
  obtain ⟨q, hq, hp, hb, hd⟩ := hf P hP
  have he := hb.energy hq.initial_mem
  have hG := (hq.source_bound hK hP he hB (le_max_left _ _) (le_max_right _ _)).1
  have hfin := hd.finite hP.2.1 hA hL hG (hq.forward_memLp hK hP)
  exact ⟨q, hq, hq.localBounds hP hp, he, hfin.output hP.2.1 hA hL hq.initial_mem hG⟩

/-- The exact interface used by `Split.decomposition`. -/
theorem representation (hK : Body K) (hB : 0 ≤ B) (hI : Inputs K L B C)
    (hCD : C ≤ D) (hD : 2 * B ^ 2 ≤ D) (h1 : 1 ≤ D) : Split.Representation K L D := by
  intro P hP
  obtain ⟨q, hq, hloc, he, ho⟩ := hI P hP
  obtain ⟨hG, hbound⟩ := hq.source_bound hK hP he hB hD h1
  exact ⟨q.G K P, q.V₀ + q.V₁, hG, hbound, hq.measurable₀.add hq.measurable₁,
    hq.eq_add_potential ho, hloc.majorant hCD⟩

/-- One coefficient works for the squared source norm and both local terms. -/
theorem representation_max (hK : Body K) (hB : 0 ≤ B) (hI : Inputs K L B C) :
    Split.Representation K L (max C (max (2 * B ^ 2) 1)) :=
  representation hK hB hI (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

theorem FiniteInputs.representation (hf : FiniteInputs K L B C) (hK : Body K)
    (hA : 0 ≤ A) (hL : ProjectedKernelBound L A) (hB : 0 ≤ B) :
    Split.Representation K L (max C (max (2 * B ^ 2) 1)) :=
  representation_max hK hB (hf.inputs hK hA hL hB)

/-- In particular it suffices to specify the projected kernel on ordinary
unshifted heat gradients. The finite negative-time Duhamel formula, the
limit at −∞ and the extended stress bounds are then consequences. -/
theorem representation_of_projectedGradient (hK : Body K) (hA : 0 ≤ A)
    (hL : ProjectedKernelBound L A) (hB : 0 ≤ B)
    (h : ∀ P : EnergyData, P.Valid K → ∃ q : Pieces, q.Cutoff K L P B ∧
      q.Pointwise K P C ∧ HeatBalance q.initial ∧ ProjectedGradient L q.initial) :
    Split.Representation K L (max C (max (2 * B ^ 2) 1)) := by
  refine FiniteInputs.representation ?_ hK hA hL hB
  intro P hP
  obtain ⟨q, hq, hp, he, hg⟩ := h P hP
  exact ⟨q, hq, hp, he, hg.pastFormula hq.initial_mem P.h P.T⟩

/-- Lemma 9 conditional on the indicated cutoff and heat inputs, the
projected kernel bound, energy testing and centered Poincaré. -/
theorem spaceTimeEstimate {R : ℝ → ℝ}
    (hK : Body K) (hA : 0 ≤ A) (hL : ProjectedKernelBound L A)
    (hB : 0 ≤ B) (hI : Inputs K L B C)
    (hE : 0 ≤ E) (he : Poincare.EnergyBound K E)
    (hR : ∀ r ≥ 4, 0 ≤ R r) (hc : Poincare.CenteredBound R) : SpaceTimeEstimate K := by
  obtain ⟨M, hM, hd⟩ := Split.decomposition hA hL (by positivity) (representation_max hK hB hI)
  exact Poincare.spaceTimeEstimate hK hM hd hE he hR hc

end Finn.Extension
