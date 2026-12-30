-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StationaryBoostLocal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryBoost

/-! Interior bootstrap for the stationary limit. Absorb the drift into
the stress, apply the linear estimate twice at each order, and recover
the global pressure only after the velocity is smooth.

The linear estimate is proved in this development. In the namespace
`Interior`, `profile` constructs a compact averaging kernel whose scale
derivative splits into a solenoidal Laplacian and a gradient. The weak
identities then give `formula` on a ball. At radius t² the stress term
in the resulting integral has size O(t) and Lipschitz constant O(1/t).
Splitting at the square root of the distance gives `potential_half`.
For half-Hölder stress, cancellation gives a bounded spatial derivative
of the integrand, yielding `potential_one`. Localization gives
`linearRegularity`, and `Stokes.regularity` differentiates the weak
system to get all higher orders. -/

variable {Ω : Set Plane} {U E : Field} {k : ℕ}

private theorem free_of_solenoidal (hu : ContinuousOn U Ω) (hs : Solenoidal Ω U) :
    DivFree Ω U := by
  intro g hg
  have h := hs g ⟨hg.1,hg.2.1,subset_univ _⟩
  rw [dx, setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_finsetSum _ (fun j _ => int_coordinate hu (testDx hg j) j)] at h
  · exact h
  · intro x hx
    simp [Dx, fderiv_of_notMem_tsupport ℝ (mt (@hg.2.2 x) hx)]

/-- Only the total field is assumed solenoidal across the boundary.
Subtract the smooth lift on interior tests. -/
theorem free_of_lift (hu : ContinuousOn U Ω) (hE : Lift E) (hs : Solenoidal Ω (U + E)) :
    DivFree Ω U := by
  have he : SmoothTest univ E := ⟨hE.1,hE.2.1,subset_univ _⟩
  have hf := free_of_solenoidal hE.1.continuous.continuousOn
    (Geometry.datum_of_smoothTest he hE.2.2.2.1).2
  intro g hg
  have h := free_of_solenoidal (U := U + E) (hu.add hE.1.continuous.continuousOn) hs g hg
  have heq (j : Fin 2) :
      (∫ x, (U + E) x j * Dx j g x) =
        (∫ x, U x j * Dx j g x) + ∫ x, E x j * Dx j g x := by
    simp only [Pi.add_apply, PiLp.add_apply, add_mul]
    exact integral_add (int_coordinate hu (testDx hg j) j)
      (int_coordinate hE.1.continuous.continuousOn (testDx hg j) j)
  simp_rw [heq, Finset.sum_add_distrib] at h
  rwa [hf g ⟨hg.1,hg.2.1,subset_univ _⟩,add_zero] at h

def stress (U : Field) : Force := tensor U U + tensor U (fun _ => e₁)

theorem stress_smooth (hu : ContDiffOn ℝ k U Ω) (j : Fin 2) :
    ContDiffOn ℝ k (fun x => stress U x j) Ω :=
  (column_smooth hu hu j).add (column_smooth hu (contDiffOn_const (c := e₁)) j)

theorem stress_half (ho : IsOpen Ω) (hu : ContDiffOn ℝ k U Ω) (hh : Through Ω k U)
    (j : Fin 2) : Through Ω k (fun x => stress U x j) :=
  (hh.column hh ho hu hu j).add
    (hh.column (Through.const ho k e₁) ho hu contDiffOn_const j) ho
    (column_smooth hu hu j) (column_smooth hu (contDiffOn_const (c := e₁)) j)

theorem terms (U φ : Field) (x : Plane) :
    SteadyWeak.terms U φ x = ∑ j, (inner ℝ (U x) (Dx j (Dx j φ) x) +
      inner ℝ (stress U x j) (Dx j φ x)) := by
  simp [SteadyWeak.terms, stress, lap, pair, grad, Fin.sum_univ_two, tensor,
    inner_add_right, inner_add_left, e₁]
  ring

theorem linear_system (hu : ContinuousOn U Ω) (hd : DivFree Ω U)
    (hw : SteadyWeak.Equation Ω U) : Stokes Ω U (stress U) := by
  have hc (j) : ContinuousOn (fun x => stress U x j) Ω :=
    (stress_smooth (k := 0) (by simpa using hu) j).continuousOn
  refine ⟨hu,hc,hd,fun φ hφ hz => ?_⟩
  have h := (hw φ hφ hz).2
  have hi (j) := int_dot hu (testDx (testDx hφ j) j)
  have hs (j) := int_dot (hc j) (testDx hφ j)
  simp_rw [terms] at h
  rw [dx, setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_finsetSum _ (fun j _ => (hi j).fun_add (hs j))] at h
  · simp_rw [fun j => integral_add (hi j) (hs j)] at h
    exact h
  · intro x hx
    have h₁ (j) : Dx j φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hh => hx ((testDx hφ j).2.2 hh)
    have h₂ (j) : Dx j (Dx j φ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hh => hx ((testDx (testDx hφ j) j).2.2 hh)
    simp [h₁,h₂]

/-- First gain half a derivative, transfer the Hölder estimate to the
nonlinear stress, and then gain a full derivative at this order. -/
theorem step (hr : LinearRegularity) (ho : IsOpen Ω) (h : Stokes Ω U (stress U))
    (hu : ContDiffOn ℝ k U Ω) : ContDiffOn ℝ (k+1 : ℕ) U Ω := by
  obtain ⟨_,hh,hgain⟩ := h.regularity hr ho (stress_smooth hu)
  exact hgain (stress_half ho hu hh)

theorem smooth (hr : LinearRegularity) (ho : IsOpen Ω) (hu : ContinuousOn U Ω)
    (hd : DivFree Ω U) (hw : SteadyWeak.Equation Ω U) : ContDiffOn ℝ ∞ U Ω := by
  have h := linear_system hu hd hw
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using hu
  | succ k ih => exact step hr ho h ih

theorem elliptic {K : Set Plane} {E : Field} (hK : Body K) (hE : Lift E)
    (hr : LinearRegularity) : SteadyPass.Elliptic K E := by
  apply StationaryInterior.elliptic hK hE
  intro a _ U Ω hb hs hw
  have hu : ContinuousOn U Ω := hb.1.mono subset_closure
  exact smooth hr (Dirichlet.exterior_open hK a) hu (free_of_lift hu hE hs) hw

/-- The local linear estimates, the nonlinear bootstrap and the global
pressure construction together discharge the stationary interior input. -/
theorem elliptic_direct {K : Set Plane} {E : Field} (hK : Body K) (hE : Lift E) :
    SteadyPass.Elliptic K E :=
  elliptic hK hE linearRegularity

end Finn.StationaryBoost
