-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyContinuity
public import Finn.EnergyUnique
public import Finn.MixedTest
public import Finn.Far

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PerturbationApply

open EnergyContinuity EnergyUnique StressEstimate

/-- Global existence for finite-energy data. Neither convergence nor a
time-uniform norm bound is part of the input. -/
def Existence (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ E, Lift E → ∀ h, Start h → ∀ f, Datum (exterior K a) f →
    ∃ u, WeakSolution (exterior K a) E h f u

/-- The short-window smoothing needed only for the difference from the
rest solution at a sufficiently late restart. -/
def LocalRestart (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ E, Lift E → ∀ h, Start h →
    ∀ U, Steady (exterior K a) U → ∀ v, WeakSolution (exterior K a) E h 0 v →
    UniformLimit (exterior K a) v U →
    ∀ f, Datum (exterior K a) f → ∀ u, WeakSolution (exterior K a) E h f u →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ Restart.LocalSmoothing ENNReal.ofReal
        (fourth (exterior K a) (u-v)) (fun t => eLpNorm ((u-v) t) ⊤ (dx (exterior K a))) δ C

variable {K Ω : Set Plane} {a ε B : ℝ} {E f : Field} {h : Speed} {u v w : Flow}
    {G F : Stress}

/-- Finiteness of the spatially weighted integral before taking real parts.
This rules out any contribution from the default value of infinity. -/
theorem combined_lt_top (st : SpaceTimeEstimate K) {T : ℝ}
    (hp : (EnergyData.mk a h T f w F).Valid K) :
    combinedMass (exterior K a) w T < ⊤ := by
  obtain ⟨C,_,hC⟩ := st
  have hi := (Disc.valid_mass_lt_top hp).2
  exact (hC _ hp).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi)

/-- The two energy estimates imply the scalar hypothesis used to prevent
crossing the barrier. -/
theorem testing_real (hs : Mixed.WeightedEmbedding B) (hB : 1 ≤ B) (hfar : far ⊆ Ω)
    (hi : Datum Ω f) (hv : ∀ t ≥ 0, sizeX Ω (v t) ≤ ENNReal.ofReal ε)
    (hp : Path Ω w G F) {T : ℝ} (hT : 0 < T) (hJ : combinedMass Ω w T < ⊤)
    (ht : strainEnergy Ω w G T ≤ 2 * (eLpNorm f 2 (dx Ω)^2 + interaction Ω v w T)) :
    (strainEnergy Ω w G T).toReal ≤ 2 * initialSize Ω f ^ 2 +
      uniform B * ε ^ 2 * ((strainEnergy Ω w G T).toReal + (combinedMass Ω w T).toReal) := by
  have hm := interaction_bound hs hB hfar hv (hp.energy T hT) (hp.gradient T hT) (hp.traces T) hJ
  have hall := ht.trans (mul_le_mul_right (add_le_add le_rfl hm) _)
  have hfin : eLpNorm f 2 (dx Ω)^2 < ⊤ := ENNReal.pow_lt_top hi.1.eLpNorm_lt_top
  have hB₀ := zero_le_one.trans hB
  have hb := ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num : (2:ℝ≥0∞) < ⊤)
    (ENNReal.add_lt_top.mpr ⟨hfin,ENNReal.ofReal_lt_top⟩)).ne hall
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add hfin.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), mul_add, ← mul_assoc, ← mul_assoc] at hb
  have hc : 2 * B ≤ uniform B := by unfold uniform; linarith [sq_nonneg ladyConstant.toReal]
  exact hb.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by positivity)))

theorem path_of_valid (hvalid : ∀ T > 0, (EnergyData.mk a h T f w F).Valid K)
    (ht : EnergyTest.Testing K) : ∃ G, Path (exterior K a) w G F := by
  have hclass : ∀ T > 0, EnergyClass (exterior K a) w T :=
    fun T hT => (hvalid T hT).2.2.2.2.2.1
  obtain ⟨G,htr,hG⟩ := PatchGrad.global_gradient _ _ hclass
  refine ⟨G, hclass, ?_, hG, htr, ?_⟩
  · have h₁ := hvalid 1 zero_lt_one
    exact (h₁.2.2.2.1.1).ae_eq h₁.2.2.2.2.2.2.1.symm
  · intro T hT
    exact linearIdentity_of_testing ht (hvalid T hT) G (hG T hT)
      (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) htr)

theorem step (hK : Body K) (hst : SpaceTimeEstimate K) (test : EnergyTest.Testing K)
    (hs : Mixed.WeightedEmbedding B) (hB : 1 ≤ B) (hmix : Mixed.TestingBound K)
    (hex : Existence K) (hr : LocalRestart K) : PerturbationStep K := by
  refine ⟨uniform B,1/4,1,uniform_pos hB,by norm_num,zero_lt_one,?_⟩
  intro a ha E hE h hh U hU v hv hlim ε _hε hX f hf _hd _hsmall
  obtain ⟨u,hu⟩ := hex a ha E hE h hh f hf
  let Ω := exterior K a
  have hΩ : MeasurableSet Ω :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).measurableSet.compl
  have hfar := Far.far_subset_exterior hK ha
  have hvalid : ∀ T > 0, (EnergyData.mk a h T f (u-v) (nonlinearStress v (u-v))).Valid K := by
    intro T hT
    rw [← forcing_eq_nonlinearStress u v]
    exact two_data_valid hΩ ha hE hh hu hv hf hT
  obtain ⟨G,hp⟩ := path_of_valid hvalid test
  have hi : (u-v) 0 =ᵐ[dx Ω] f := (hvalid 1 zero_lt_one).2.2.2.2.2.2.1
  refine ⟨u-v, G, by simpa using hu, hvalid,hp.trace,hp.finite,hp.continuous,
    InitialEnergy.zero_energy _ _ _ _ hi, ?_, ?_,hp.ae_four hΩ,Fourth.local_integrability hΩ hp.energy,
    ?_,hr a ha E hE h hh U hU v hv hlim f hf u hu⟩
  · intro T hT
    exact testing_real hs hB hfar hf hX hp hT (combined_lt_top hst (hvalid T hT))
      (hmix hΩ ha hE hh hu hv hf hT (hp.gradient T hT) (hp.traces T))
  · intro T hT
    exact tensor_bound hs hB hfar hΩ hf hX (hp.energy T hT) (hp.gradient T hT)
      (hp.traces T) (combined_lt_top hst (hvalid T hT))
  · intro T hT
    rcases hT.eq_or_lt with ht|ht
    · subst T
      simpa using mul_nonneg (uniform_pos hB).le (sq_nonneg (strainEnergy Ω (u-v) G 0).toReal)
    · exact (Fourth.fourth_integral hΩ ht.le (hp.energy T ht) (hp.gradient T ht)
        (hp.traces T) (hp.finite T ht.le)).trans (mul_le_mul_of_nonneg_right
          (by unfold uniform; linarith [sq_nonneg ladyConstant.toReal]) (sq_nonneg _))

end Finn.PerturbationApply
