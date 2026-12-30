-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Perturbation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-- Section 5 target, with no perturbation. The velocity of the steady
solution is the same for every speed profile. -/
def FromRest (K : Set Plane) : Prop :=
  ∃ (b : ℝ) (ε : ℝ → ℝ), 0 < b ∧ b ≤ 1/4 ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    ∀ a ∈ Ioc 0 b, 0 ≤ ε a ∧
    ∃ U, Steady (exterior K a) U ∧ sizeX (exterior K a) U ≤ ENNReal.ofReal (ε a) ∧
      (∀ V, Steady (exterior K a) V → V =ᵐ[dx (exterior K a)] U) ∧
      ∀ E, Lift E → ∀ h, Start h →
        ∃ v, WeakSolution (exterior K a) E h 0 v ∧ UniformLimit (exterior K a) v U ∧
          ∀ t ≥ 0, sizeX (exterior K a) (v t) ≤ ENNReal.ofReal (ε a)

/-- Uniqueness needed for the solutions in the small-body range. -/
def WeakUniqueness (K : Set Plane) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Ioc (0:ℝ) r, ∀ E, Lift E → ∀ h, Start h → ∀ u₀, Datum (exterior K a) u₀ →
    ∀ v u, WeakSolution (exterior K a) E h u₀ v → WeakSolution (exterior K a) E h u₀ u →
      Same (exterior K a) v u

/-- Open analytical steps in the perturbation argument, before the
uniform energy estimate. Their precise content is in PerturbationBounds. -/
def PerturbationStep (K : Set Plane) : Prop :=
  ∃ D r m : ℝ, 0 < D ∧ 0 < r ∧ 0 < m ∧ ∀ a ∈ Ioc (0:ℝ) r, ∀ E, Lift E → ∀ h, Start h →
    ∀ U, Steady (exterior K a) U → ∀ v, WeakSolution (exterior K a) E h 0 v →
    UniformLimit (exterior K a) v U →
    ∀ ε ∈ Icc (0:ℝ) m, (∀ t ≥ 0, sizeX (exterior K a) (v t) ≤ ENNReal.ofReal ε) →
    ∀ u₀, Datum (exterior K a) u₀ → 0 < initialSize (exterior K a) u₀ →
      ε * initialSize (exterior K a) u₀ ≤ m →
      ∃ w G, WeakSolution (exterior K a) E h u₀ (v + w) ∧
        PerturbationBounds K a h u₀ v w ε D G

theorem weak_congr_datum {Ω : Set Plane} {E f g : Field} {h : ℝ → ℝ} {u : Flow}
    (hu : WeakSolution Ω E h f u) (heq : f =ᵐ[dx Ω] g) : WeakSolution Ω E h g u :=
  ⟨hu.1, hu.2.1.trans heq, hu.2.2⟩

/-- Section 6 reduction. The smallness constant and the Reynolds threshold
are chosen before the speed, data and energy solution. -/
theorem starting_of_rest {K : Set Plane} (hrest : FromRest K)
    (huniq : WeakUniqueness K) (hst : SpaceTimeEstimate K) (hp : PerturbationStep K) :
    StartingProblem K := by
  obtain ⟨b, ε, hb, hb', hlim, hrest⟩ := hrest
  obtain ⟨D, r, m, hD, hr, hm, hpert⟩ := hp
  obtain ⟨r', hr', huq⟩ := huniq
  obtain ⟨δ, c, hδ, hc, hdecay⟩ := perturbation_decay hst hD
  have hsmall := hlim.eventually (gt_mem_nhds (lt_min hδ hm))
  obtain ⟨a₀, ha₀, ha₀'⟩ := (nhdsGT_basis_Ioc (0:ℝ)).mem_iff.mp hsmall
  refine ⟨min (min a₀ b) (min r r'), min c m, ε, lt_min (lt_min ha₀ hb) (lt_min hr hr'),
    (min_le_left _ _).trans ((min_le_right _ _).trans hb'), lt_min hc hm, hlim, ?_⟩
  intro a ha
  obtain ⟨hleft, hright⟩ := le_min_iff.mp ha.2
  obtain ⟨ha₁, ha₂⟩ := le_min_iff.mp hleft
  obtain ⟨har, har'⟩ := le_min_iff.mp hright
  have hes : ε a < min δ m := ha₀' (show a ∈ Ioc 0 a₀ from ⟨ha.1, ha₁⟩)
  obtain ⟨he, U, hU, hX, hsteady, hv⟩ := hrest a ⟨ha.1, ha₂⟩
  refine ⟨he, U, hU, hX, hsteady, ?_⟩
  intro E hE h hh u₀ hu₀ hsmall₀
  obtain ⟨v, hweak, hconv, hx⟩ := hv E hE h hh
  have hun := huq a ⟨ha.1,har'⟩ E hE h hh u₀ hu₀
  by_cases hzero : u₀ =ᵐ[dx (exterior K a)] 0
  · have hsol := weak_congr_datum hweak hzero.symm
    exact ⟨v, hsol, fun v' hv' => hun v' v hv' hsol, hconv, fun _ => hx⟩
  have hd : 0 < initialSize (exterior K a) u₀ := by
    exact ENNReal.toReal_pos (mt (eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp hzero)
      hu₀.1.eLpNorm_ne_top
  obtain ⟨w, G, hsol, hw⟩ := hpert a ⟨ha.1,har⟩ E hE h hh U hU v hweak hconv (ε a)
    ⟨he, hes.le.trans (min_le_right _ _)⟩ hx u₀ hu₀ hd (hsmall₀.trans (min_le_right _ _))
  have hwlim := hdecay a h u₀ v w (ε a) G hw hd
    ⟨he, hes.le.trans (min_le_left _ _)⟩ (hsmall₀.trans (min_le_left _ _))
  exact ⟨v+w, hsol, fun u hu => hun u (v+w) hu hsol,
    uniform_add hconv hwlim, fun hz => (hzero hz).elim⟩

end Finn
