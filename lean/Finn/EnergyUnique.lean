-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Reduction
public import Finn.EnergyUniqueGronwall
public import Finn.EnergyUniqueInterval

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.EnergyUnique

/-! ## Uniqueness in the two-dimensional energy class

Subtract the weak equations and apply the linear zero-trace energy identity.
The Ladyzhenskaya estimate gives a time-integrable Gronwall coefficient.
Every conclusion is an equality on each individual time slice. -/

/-- The remaining analytic input at scale a. The forcing is an arbitrary
square-integrable tensor. No nonlinear solution or uniqueness occurs here. -/
def LinearTesting (K : Set Plane) (a : ℝ) : Prop :=
  ∀ (h : ℝ → ℝ) (T : ℝ) (z : Flow) (F : Stress),
    let P := EnergyData.mk a h T 0 z F
    P.Valid K → LinearIdentity K P

variable {K Ω : Set Plane} {a : ℝ} {h : ℝ → ℝ} {E u₀ : Field} {v u : Flow}

/-- A scalar integral inequality for the squared L² distance suffices.
Boundedness of the distance on compact time intervals is enough. -/
theorem same_of_gronwall {A : ℝ → ℝ≥0∞}
    (hA : ∀ T > 0, (∫⁻ t in Ioo 0 T, A t) < ⊤)
    (hD : ∀ T > 0, (⨆ t ∈ Icc 0 T, distanceSq Ω v u t) < ⊤)
    (hi : ∀ t ≥ 0, distanceSq Ω v u t ≤ ∫⁻ r in Ioo 0 t, A r * distanceSq Ω v u r) :
    Same Ω v u := by
  intro t ht
  have he := gronwall_zero hA hD hi t ht
  unfold distanceSq at he
  have he' := (eLpNorm_eq_zero_iff two_ne_zero).mp (eq_zero_of_pow_eq_zero he)
  filter_upwards [he'] with y hy
  exact sub_eq_zero.mp hy

theorem weight_memLp (hΩ : MeasurableSet Ω) (hE : Lift E) (hh : Start h)
    (hv : WeakSolution Ω E h u₀ v) (hu : WeakSolution Ω E h u₀ u) {T : ℝ} (hT : 0 < T) :
    MemLp (weight v u) 4 (cylinder Ω 0 T) :=
  (solution_memLp_four hΩ hE hh hv hT).norm.add (solution_memLp_four hΩ hE hh hu hT).norm

/-- The integral inequality for the actual weak solutions. Its coefficient
is the fourth-power spatial mass of |v| + |u| times the squared Ladyzhenskaya
constant. No smallness assumption on either solution is required. -/
theorem solution_inequality (hΩ : MeasurableSet (exterior K a)) (test : LinearTesting K a)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hE : Lift E) (hh : Start h)
    (hv : WeakSolution (exterior K a) E h u₀ v)
    (hu : WeakSolution (exterior K a) E h u₀ u) (T : ℝ) (hT : 0 ≤ T) :
    distanceSq (exterior K a) v u T ≤ ∫⁻ t in Ioo 0 T,
      coefficient (exterior K a) v u t * distanceSq (exterior K a) v u t := by
  rcases hT.eq_or_lt with h0 | hpos
  · subst T
    have he : (v - u) 0 =ᵐ[dx (exterior K a)] 0 := by
      filter_upwards [hv.2.1, hu.2.1] with y hy hy'
      exact sub_eq_zero.mpr (hy.trans hy'.symm)
    rw [distanceSq, (eLpNorm_eq_zero_iff two_ne_zero).mpr he]
    simp
  have hp := difference_valid hΩ ha hE hh hv hu hpos
  obtain ⟨_, _, _, _, hf, hen, _⟩ := id hp
  obtain ⟨G, hG, htr⟩ := hen.2.2
  have hb := endpoint hp (test _ _ _ _ hp) hG htr
  refine difference_inequality hΩ (weight_memLp hΩ hE hh hv hu hpos) hf hG htr ?_
  simpa only [distanceSq, inputMass, eLpNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add, stressMass, Poincare.dirichlet] using hb

/-- Uniqueness up to spatial null sets at every nonnegative time, with
no additional assumption of strong time continuity. -/
theorem same (hΩ : MeasurableSet (exterior K a)) (test : LinearTesting K a)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hE : Lift E) (hh : Start h)
    (hv : WeakSolution (exterior K a) E h u₀ v)
    (hu : WeakSolution (exterior K a) E h u₀ u) : Same (exterior K a) v u := by
  refine same_of_gronwall
    (fun _ hT => coefficient_finite (weight_memLp hΩ hE hh hv hu hT))
    ?_ (solution_inequality hΩ test ha hE hh hv hu)
  intro T hT
  obtain ⟨_, _, _, _, _, hen, _⟩ := difference_valid hΩ ha hE hh hv hu hT
  refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_) (ENNReal.pow_lt_top (n := 2) hen.2.1)
  exact pow_le_pow_left₀ bot_le
    (le_biSup (fun t => eLpNorm ((v - u) t) 2 (dx (exterior K a))) ht) 2

/-- The small-radius form used by `Finn.starting_of_rest`. The testing
radius is truncated at the upper scale of `EnergyData.Valid`. -/
theorem weakUniqueness (hK : Body K)
    (testing : ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Ioc (0 : ℝ) r, LinearTesting K a) :
    WeakUniqueness K := by
  obtain ⟨r, hr, ht⟩ := testing
  refine ⟨min r (1/4), lt_min hr (by norm_num), ?_⟩
  intro a ha E hE h hh u₀ _ v u hv hu
  have hΩ : MeasurableSet (exterior K a) :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.measurableSet.compl
  exact same hΩ (ht a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩)
    ⟨ha.1, ha.2.trans (min_le_right _ _)⟩ hE hh hv hu

/-- Use the very same energy-testing input as in Lemmas 3 and 9. -/
theorem weakUniqueness_of_testing (hK : Body K) (test : EnergyTest.Testing K) :
    WeakUniqueness K := by
  refine weakUniqueness hK ⟨1/4, by norm_num, ?_⟩
  intro a _ h T z F
  exact fun hp => linearIdentity_of_testing test hp

end Finn.EnergyUnique
