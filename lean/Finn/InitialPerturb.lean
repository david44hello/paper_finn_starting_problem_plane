-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.PerturbationApply
public import Finn.SmoothingSpace
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.InitialPerturb

open EnergyUnique

/-! Section 6. The existence input concerns the homogeneous boundary
problem for w. The field v supplying the coefficients may have nonzero
boundary values. We use its own momentum equation only when forming v + w. -/

/-- A solenoidal background with the prescribed boundary motion, local
energy regularity after lifting, and a global spatial L⁴ bound. -/
structure Background (Ω : Set Plane) (E : Field) (h : Speed) (v : Flow) : Prop where
  weak : WeakContinuous Ω v
  sol : ∀ t ≥ 0, Solenoidal Ω (v t + h t • E)
  energy : ∀ T > 0, EnergyClass Ω (fun t => v t + h t • E) T
  four : (⨆ t ≥ (0 : ℝ), eLpNorm (v t) 4 (dx Ω)) < ⊤

/-- The disturbance has zero trace. Its stress consists of the two mixed
products with v and the quadratic product of w with itself. -/
structure Disturbed (Ω : Set Plane) (h : Speed) (v : Flow) (f : Field) (w : Flow) : Prop where
  weak : WeakContinuous Ω w
  initial : w 0 =ᵐ[dx Ω] f
  sol : ∀ t ≥ 0, Solenoidal Ω (w t)
  energy : ∀ T > 0, EnergyClass Ω w T
  momentum : Momentum Ω (Ioi 0) h w (nonlinearStress v w)

/-- Ordinary global energy solvability of the disturbed equation for
arbitrary L² data. The background need not satisfy a momentum equation. -/
def Existence (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ E, Lift E → ∀ h, Start h →
    ∀ v, Background (exterior K a) E h v →
    ∀ f, Datum (exterior K a) f → ∃ w, Disturbed (exterior K a) h v f w

variable {K Ω : Set Plane} {a ε B : ℝ} {E f : Field} {h : Speed} {u v w : Flow}

/-- The pointwise-in-time estimate in Theorem 1(3) controls the actual
velocity, including the part accounting for the boundary motion. -/
theorem uniform_four (hv : WeakContinuous Ω v)
    (hX : ∀ t ≥ 0, sizeX Ω (v t) ≤ ENNReal.ofReal ε) :
    (⨆ t ≥ (0 : ℝ), eLpNorm (v t) 4 (dx Ω)) ≤ 4 * ENNReal.ofReal ε :=
  iSup₂_le fun t ht => (Smoothing.four_le_sizeX (hv.1 t ht).aestronglyMeasurable).trans
    (mul_le_mul_right (hX t ht) _)

theorem background_of_rest (hv : WeakSolution Ω E h 0 v)
    (hX : ∀ t ≥ 0, sizeX Ω (v t) ≤ ENNReal.ofReal ε) : Background Ω E h v :=
  ⟨hv.1, hv.2.2.1, hv.2.2.2.1, (uniform_four hv.1 hX).trans_lt
    (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)⟩

/-- Closure under differences gives closure under addition, using
v + w = v - ((w - w) - w). This also adds the weak gradients in the
graph closure defining the zero trace. -/
private theorem add_of_sub {P : Flow → Prop}
    (sub : ∀ {x y}, P x → P y → P (x - y)) (hv : P v) (hw : P w) : P (v + w) := by
  simpa only [sub_self, zero_sub, sub_neg_eq_add] using sub hv (sub (sub hw hw) hw)

theorem energy_add {T : ℝ} (hv : EnergyClass Ω v T) (hw : EnergyClass Ω w T) :
    EnergyClass Ω (v + w) T :=
  add_of_sub (P := fun z => EnergyClass Ω z T) energy_sub hv hw

theorem continuous_add (hv : WeakContinuous Ω v) (hw : WeakContinuous Ω w) :
    WeakContinuous Ω (v + w) :=
  add_of_sub (P := WeakContinuous Ω) continuous_sub hv hw

/-- Add the tested equations on the same time interval. Both full test
integrands are integrable, which justifies the Bochner integral identity. -/
theorem momentum_add {I : Set ℝ} {F G : Stress}
    (hv : Momentum Ω I h v F) (hw : Momentum Ω I h w G) :
    Momentum Ω I h (v + w) (F + G) := by
  intro φ hφ
  obtain ⟨iv, ev⟩ := hv φ hφ
  obtain ⟨iw, ew⟩ := hw φ hφ
  have he := integral_add iv iw
  rw [ev, ew, add_zero] at he
  simp only [Pi.add_apply, inner_add_left, pair, Finset.sum_add_distrib, add_sub_add_comm]
  simpa only [Pi.add_def, pair] using And.intro (iv.add iw) he

/-- The perturbation stress restores precisely the missing terms. -/
theorem stress_add (v w : Flow) :
    negativeProduct v v + nonlinearStress v w = negativeProduct (v + w) (v + w) := by
  have he := forcing_eq_nonlinearStress (v + w) v
  rw [add_sub_cancel_left] at he
  rw [← he, forcing, add_sub_cancel]

/-- Superpose the disturbance and the actual solution from rest. The
boundary lift is added exactly once. -/
theorem weakSolution_add (hE : Lift E) (hv : WeakSolution Ω E h 0 v)
    (hw : Disturbed Ω h v f w) : WeakSolution Ω E h f (v + w) := by
  have lift_add (t : ℝ) : (v + w) t + h t • E = v t + h t • E + w t :=
    add_right_comm _ _ _
  refine ⟨continuous_add hv.1 hw.weak, ?_, ?_, ?_, ?_⟩
  · simpa only [Pi.add_apply, zero_add] using hv.2.1.add hw.initial
  · intro t ht
    have hd : Datum Ω (v t + h t • E) :=
      ⟨(hv.1.1 t ht).add (((Tested.lift_memLp hE).restrict Ω).const_smul _), hv.2.2.1 t ht⟩
    have hdw : Datum Ω (w t) := ⟨hw.weak.1 t ht, hw.sol t ht⟩
    rw [lift_add]
    simpa only [one_smul] using Lift.solenoidal_add_smul hd hdw 1
  · intro T hT
    simp_rw [lift_add]
    exact energy_add (hv.2.2.2.1 T hT) (hw.energy T hT)
  · change Momentum Ω (Ioi 0) h (v + w) (negativeProduct (v + w) (v + w))
    rw [← stress_add]
    exact momentum_add hv.2.2.2.2 hw.momentum

/-- Existence at each scale with a bounded solution from rest.
No smallness condition on the datum or the size bound is needed here. -/
theorem exists_weakSolution (hex : Existence K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hv : WeakSolution (exterior K a) E h 0 v)
    (hX : ∀ t ≥ 0, sizeX (exterior K a) (v t) ≤ ENNReal.ofReal ε)
    (hf : Datum (exterior K a) f) : ∃ u, WeakSolution (exterior K a) E h f u := by
  obtain ⟨w, hw⟩ := hex a ha E hE h hh v (background_of_rest hv hX) f hf
  exact ⟨v + w, weakSolution_add hE hv hw⟩

/-- Section 5 and disturbed solvability give global existence for every
datum throughout the same small-body range as the start from rest. -/
theorem existence_of_rest (hrest : FromRest K) (hex : Existence K) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/4 ∧ ∀ a ∈ Ioc 0 b, ∀ E, Lift E → ∀ h, Start h →
      ∀ f, Datum (exterior K a) f → ∃ u, WeakSolution (exterior K a) E h f u := by
  obtain ⟨b, _, hb, hb', _, rest⟩ := hrest
  refine ⟨b, hb, hb', ?_⟩
  intro a ha E hE h hh f hf
  obtain ⟨_, _, _, _, _, start⟩ := rest a ha
  obtain ⟨v, hv, _, hX⟩ := start E hE h hh
  exact exists_weakSolution hex ⟨ha.1, ha.2.trans hb'⟩ hE hh hv hX hf

open StressEstimate

/-- Once u has been constructed, the estimates apply to u - v without
any existence assumption. The same constant works for every datum. -/
theorem bounds_of_solution (hK : Body K) (hst : SpaceTimeEstimate K)
    (test : EnergyTest.Testing K) (hs : Mixed.WeightedEmbedding B) (hB : 1 ≤ B)
    (hmix : Mixed.TestingBound K) (hr : PerturbationApply.LocalRestart K)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hE : Lift E) (hh : Start h)
    {U : Field} (hU : Steady (exterior K a) U) (hv : WeakSolution (exterior K a) E h 0 v)
    (hlim : UniformLimit (exterior K a) v U)
    (hX : ∀ t ≥ 0, sizeX (exterior K a) (v t) ≤ ENNReal.ofReal ε)
    (hf : Datum (exterior K a) f) (hu : WeakSolution (exterior K a) E h f u) :
    ∃ G, PerturbationBounds K a h f v (u - v) ε (uniform B) G := by
  have hΩ := Tested.measurable_exterior hK a
  have hfar := Far.far_subset_exterior hK ha
  have valid : ∀ T > 0, (EnergyData.mk a h T f (u - v) (nonlinearStress v (u - v))).Valid K := by
    intro T hT
    rw [← forcing_eq_nonlinearStress u v]
    exact two_data_valid hΩ ha hE hh hu hv hf hT
  obtain ⟨G, hp⟩ := PerturbationApply.path_of_valid valid test
  have hi : (u - v) 0 =ᵐ[dx (exterior K a)] f := by
    simpa only [Pi.sub_apply, sub_zero] using hu.2.1.sub hv.2.1
  have hJ (T : ℝ) (hT : 0 < T) := PerturbationApply.combined_lt_top hst (valid T hT)
  refine ⟨G, valid, hp.trace, hp.finite, hp.continuous, InitialEnergy.zero_energy _ _ _ _ hi,
    ?_, ?_, hp.ae_four hΩ, Fourth.local_integrability hΩ hp.energy, ?_,
    hr a ha E hE h hh U hU v hv hlim f hf u hu⟩
  · intro T hT
    exact PerturbationApply.testing_real hs hB hfar hf hX hp hT (hJ T hT)
      (hmix hΩ ha hE hh hu hv hf hT (hp.gradient T hT) (hp.traces T))
  · intro T hT
    exact tensor_bound hs hB hfar hΩ hf hX (hp.energy T hT) (hp.gradient T hT)
      (hp.traces T) (hJ T hT)
  · intro T hT
    rcases hT.eq_or_lt with ht | ht
    · subst T
      simpa using mul_nonneg (uniform_pos hB).le
        (sq_nonneg (strainEnergy (exterior K a) (u - v) G 0).toReal)
    · exact (Fourth.fourth_integral hΩ ht.le (hp.energy T ht) (hp.gradient T ht)
        (hp.traces T) (hp.finite T ht.le)).trans (mul_le_mul_of_nonneg_right
          (by unfold uniform; linarith [sq_nonneg ladyConstant.toReal]) (sq_nonneg _))

/-- Section 6 with only the homogeneous boundary existence input. The
remaining arguments and conclusion agree with `PerturbationApply.step`. -/
theorem step (hK : Body K) (hst : SpaceTimeEstimate K) (test : EnergyTest.Testing K)
    (hs : Mixed.WeightedEmbedding B) (hB : 1 ≤ B) (hmix : Mixed.TestingBound K)
    (hex : Existence K) (hr : PerturbationApply.LocalRestart K) : PerturbationStep K := by
  refine ⟨uniform B, 1/4, 1, uniform_pos hB, by norm_num, zero_lt_one, ?_⟩
  intro a ha E hE h hh U hU v hv hlim ε _ hX f hf _ _
  obtain ⟨u, hu⟩ := exists_weakSolution hex ha hE hh hv hX hf
  obtain ⟨G, hG⟩ := bounds_of_solution hK hst test hs hB hmix hr ha hE hh hU hv hlim hX hf hu
  exact ⟨u - v, G, by simpa using hu, hG⟩

end Finn.InitialPerturb
