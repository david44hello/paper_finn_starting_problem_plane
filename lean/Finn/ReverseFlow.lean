-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ReverseFlowSpace
public import Finn.ReverseFlowTransfer
public import Finn.EnergyTest
public import Finn.CapacityGaussian

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ReverseFlow

open EnergyTest

/-! ## The adjoint equation for the vanishing-body argument

Use the adjoint itself in an L² stress on the fixed domain. Solve the
ordinary forced Stokes problem and identify its velocity by the two
tested Duhamel identities. This requires no energy or derivative estimate
for the reversed solution and no uniqueness hypothesis. -/

variable {K : Set Plane} {T : Evolution} {Q : Window.Projection}
  {a t : ℝ} {h : Speed} {g : Field}

private theorem open_domain (hK : Body K) (a : ℝ) : IsOpen (exterior K a) :=
  (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl

/-- A single energy solution agrees with the specified adjoint at
every lag, including zero. This statement also records the equation
of that solution before the drift term is moved to the left. -/
theorem realize (ho : IsOpen (exterior K a)) (hw : Window K T)
    (hd : Window.Duality K T Q) (hF : Window.Formulas K T Q)
    (h₀ : Adjoint.Diagonal K T) (hs : ZeroSolver K) (hm : StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (t : ℝ)
    (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0)
    {v : Flow} (hsame : Same (exterior K a) (path T a h t g) v)
    (hj : ∀ r > 0, AEStronglyMeasurable (Function.uncurry v)
      (cylinder (exterior K a) r)) :
    let Ω := exterior K a
    ∃ u : Flow, u 0 = g ∧ Same Ω u v ∧ ∀ r > 0,
      (∃ G, Admissible Ω r u G) ∧ Forced Ω r 0 u 0 (load h t v) := by
  let Ω := exterior K a
  have hl (r : ℝ) (hr : 0 < r) : MemLp (Function.uncurry (load h t v)) 2 (cylinder Ω r) :=
    load_mem hh t (path_mem hw ha hh (Geometry.datum_of_smoothTest hg hdiv) hr hsame (hj r hr))
  obtain ⟨u,hi,H⟩ := stokes_solution hs ha hg hdiv hl
  refine ⟨u,hi,?_,H⟩
  intro τ hτ
  refine EventuallyEq.trans ?_ (hsame τ hτ)
  rcases hτ.eq_or_lt with he|ht
  · subst τ
    simpa [path,hi] using (h₀ a ha h hh t g hg hdiv).symm
  exact identify ho hw hd hF hm ha hh t hg hdiv hsame hi ht (H τ ht).1 (hl τ ht) (H τ ht).2

/-- Reduction for any jointly measurable choice of representatives.
Only zero-speed variational inputs enter. -/
theorem adjointEquation_of_same {U : Evolution} (hK : Body K) (hw : Window K T)
    (hd : Window.Duality K T Q) (hF : Window.Formulas K T Q)
    (h₀ : Adjoint.Diagonal K T) (hs : ZeroSolver K) (hm : StokesMild K T)
    (heq : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ g : Field,
      SmoothTest (exterior K a) g → (∀ y, divV g y = 0) →
      Same (exterior K a) (path T a h t g) (path U a h t g))
    (hj : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ g : Field,
      SmoothTest (exterior K a) g → (∀ y, divV g y = 0) → ∀ r > 0,
      AEStronglyMeasurable (Function.uncurry (path U a h t g)) (cylinder (exterior K a) r)) :
    AdjointEquation K U := by
  intro a ha h hh t g hg hdiv r hr
  have hj' := hj a ha h hh t g hg hdiv
  obtain ⟨u,_,he,H⟩ := realize (open_domain hK a) hw hd hF h₀ hs hm ha hh t hg hdiv
    (heq a ha h hh t g hg hdiv) hj'
  obtain ⟨⟨G,hG⟩,hf⟩ := H r hr
  have hp := product_eq hG.meas (hj' r hr) (fun s hs => he s hs.1.le)
  exact ⟨⟨G,admissible_congr hG (hj' r hr) (fun s hs => he s hs.1)⟩, momentum hf hp⟩

/-- Directly for the specified evolution with a jointly measurable representative. -/
theorem adjointEquation_of_joint (hK : Body K) (hw : Window K T)
    (hd : Window.Duality K T Q) (hF : Window.Formulas K T Q)
    (h₀ : Adjoint.Diagonal K T) (hs : ZeroSolver K) (hm : StokesMild K T)
    (hj : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ g : Field,
      SmoothTest (exterior K a) g → (∀ y, divV g y = 0) → ∀ r > 0,
      AEStronglyMeasurable (Function.uncurry (path T a h t g)) (cylinder (exterior K a) r)) :
    AdjointEquation K T :=
  adjointEquation_of_same hK hw hd hF h₀ hs hm
    (fun _ _ _ _ _ _ _ _ _ _ => EventuallyEq.rfl) hj

/-- The window hypotheses give the required time measurability for
the usual spatially continuous representatives. -/
theorem adjointEquation_of_stokes (hK : Body K) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) (h₀ : Adjoint.Diagonal K T)
    (hrep : ContinuousSlices K T) (hz : ZeroSolver K) (hm : StokesMild K T) :
    AdjointEquation K T := by
  have hw := Window.window_of_stokes hs hq hc hd hwg hF
  refine adjointEquation_of_joint hK hw hd hF h₀ hz hm ?_
  intro a ha h hh t g hg hdiv r _
  exact joint (open_domain hK a) hw hs hq hc hd hwg hF hrep ha hh t hg hdiv r

/-- Application using the existing zero-data solver and linear
weak-to-mild law. Only the spatial representative condition is needed
in addition to those inputs and the indicated operator laws. -/
theorem adjointEquation (hK : Body K) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) (h₀ : Adjoint.Diagonal K T)
    (hl : Tested.ProjectionLaws K T Q) (hrep : ContinuousSlices K T)
    (hz : LiftMild.Solver K) (hm : RestartNorm.LinearMild K T) : AdjointEquation K T :=
  adjointEquation_of_stokes hK hs hq hc hd hwg hF h₀ hrep (zeroSolver hz)
    (stokesMild (Window.window_of_stokes hs hq hc hd hwg hF) hq hl hm)

/-- Without any hypothesis on pointwise representatives there is a
jointly measurable version satisfying the adjoint equation. The version
agrees with the original adjoint at each lag by `chosen_same`. -/
theorem chosen_equation (hK : Body K) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) (h₀ : Adjoint.Diagonal K T)
    (hz : ZeroSolver K) (hm : StokesMild K T) :
    AdjointEquation K (chosen K T) := by
  have hw := Window.window_of_stokes hs hq hc hd hwg hF
  refine adjointEquation_of_same hK hw hd hF h₀ hz hm ?_ ?_
  · intro a ha h hh t g hg hdiv
    exact chosen_same hK hw h₀ ha hh t hg hdiv
  · intro a ha h hh t g hg hdiv r _
    exact chosen_joint hK hw hs hq hc hd hwg hF ha hh t (Geometry.datum_of_smoothTest hg hdiv) r

/-- The estimate itself is for T, including all exceptional times.
There is no spatial continuity or joint measurability assumption. -/
theorem exteriorEnergy (hK : Body K) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) (h₀ : Adjoint.Diagonal K T)
    (hz : ZeroSolver K) (hm : StokesMild K T) (ht : Testing K) :
    Capacity.ExteriorEnergy K T := by
  have hw := Window.window_of_stokes hs hq hc hd hwg hF
  have hi : Adjoint.Diagonal K (chosen K T) := by
    intro a ha h hh t g hg hdiv
    have he := chosen_same hK hw h₀ ha hh t hg hdiv 0 le_rfl
    simp only [path,sub_zero] at he
    exact he.symm.trans (h₀ a ha h hh t g hg hdiv)
  have H := EnergyTest.exteriorEnergy hK ht hi
    (chosen_equation hK hs hq hc hd hwg hF h₀ hz hm)
  intro k hk
  obtain ⟨B,hB,h⟩ := H k hk
  refine ⟨B,hB,?_⟩
  intro a ha d hd' t g hg hdiv P hP τ hτ
  have he := chosen_same hK hw h₀ ha hd' t hg hdiv τ hτ.1
  simp only [path] at he
  unfold Capacity.EnergyAt
  dsimp only
  rw [eLpNorm_congr_ae (he.sub (EventuallyEq.rfl (f := P.phi τ)))]
  exact h a ha d hd' t g hg hdiv P hP τ hτ

/-- Lemma 3 with the original adjoint and no extra assumptions on
its representatives. All the fixed-domain inputs here are shared
with the linear existence, weak-to-mild, and energy arguments. -/
theorem vanishingBody (hK : Body K) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) (h₀ : Adjoint.Diagonal K T)
    (hl : Tested.ProjectionLaws K T Q) (hz : LiftMild.Solver K)
    (hm : RestartNorm.LinearMild K T) (ht : Testing K) : VanishingBody K T := by
  have hw := Window.window_of_stokes hs hq hc hd hwg hF
  exact Capacity.vanishingBody_of_energy hK hw h₀
    (exteriorEnergy hK hs hq hc hd hwg hF h₀ (zeroSolver hz) (stokesMild hw hq hl hm) ht)

end Finn.ReverseFlow
