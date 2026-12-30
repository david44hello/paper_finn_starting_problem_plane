-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraLow
public import Finn.ReverseFlow
public import Finn.DualMildOperator

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraBridge

open Window VolterraSpace
variable {Ω K : Set Plane} {T : Evolution} {P : Projection}
  {v w f g : Field} {q a t k : ℝ} {h d : Speed} {b : Bool}

/-- The reflected clock makes the adjoint one of the two velocities.
Restricting the local regularity to exponent two suffices here. -/
theorem Interior.adjoint (hi : Interior K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) {s : ℝ} (hst : s < t)
    (hg : Datum (exterior K a) g) :
    ContDiffOn ℝ 1 (T.adjoint a h t s g) (exterior K a) := by
  have hgood : Good (exterior K a) 2 g := by
    simpa only [Good, Datum, ENNReal.ofReal_ofNat] using hg
  simpa only [flow, ite_true, neg_neg] using
    hi true a ha h hh (-t) (-s) (neg_lt_neg hst) 2 (by norm_num) le_rfl g hgood

theorem Interior.continuousSlices (hi : Interior K T) :
    ReverseFlow.ContinuousSlices K T :=
  fun _ ha _ hh _ _ hg hd _ hst =>
    (hi.adjoint ha hh hst (Geometry.datum_of_smoothTest hg hd)).continuousOn

/-- Applying the projection to a test does not change the weak
adjoint gradient. The trace graph and the C¹ representative give
the two integration by parts formulas for the same velocity. -/
theorem gradient (hK : Body K) (hi : Interior K T) (hp : Helmholtz K P)
    (hl : Finn.Tested.ProjectionLaws K T P) : DualMild.Gradient K T P := by
  intro a ha h hh s t hst g hg H hH
  obtain ⟨_,_,hp'⟩ := hp 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hp'
  obtain ⟨hm,hs,_⟩ := hp' a ha g (DualMild.smooth_mem hg.1)
  have hv := hi.adjoint ha hh hst (g := P a g) ⟨hm,hs⟩
  have he := (hl a ha h hh s t hst).1 g hg.1 hg.2
  have : IsFiniteMeasureOnCompacts (dx (exterior K a)) := by unfold dx; infer_instance
  have hcol (i : Fin 2) : Dx i (T.adjoint a h t s (P a g)) =ᵐ[dx (exterior K a)]
      fun y => H y i := by
    refine identify (open_domain hK a) hv
      ((hH.2.1.eval i).locallyIntegrable (by norm_num)) i fun v hv' => ?_
    rw [congr_left he, DualMild.parts hH hv' i]
  filter_upwards [ae_all_iff.mpr hcol] with y hy
  exact funext hy

end Finn.VolterraBridge
