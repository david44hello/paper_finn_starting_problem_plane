-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyUniqueLady
public import Finn.EnergyTestCore
public import Finn.ShiftDrift
public import Finn.ExtensionHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.EnergyUnique

/-! The only linear testing input is the endpoint energy identity. This file
also recovers the dissipation bound used in the distant-disc argument. -/

def stressMass (Ω : Set Plane) (F : Stress) (T : ℝ) :=
  ∫⁻ t in Ioo 0 T, Poincare.dirichlet Ω (F t)

def magnitude (F : Stress) (p : ℝ × Plane) := matrixSize (F p.1 p.2)

/-- Testing zₜ + h ∂₁z − Δz + ∇p = div f with z. The sign of the
stress term is fixed by `Momentum`. For valid data all terms are finite. -/
def LinearIdentity (K : Set Plane) (P : EnergyData) : Prop :=
  let Ω := exterior K P.a
  ∀ G : Stress, MemLp (Function.uncurry G) 2 (cylinder Ω 0 P.T) →
    (∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ZeroTrace Ω (P.z t) (G t)) →
    EnergyTest.Balance Ω P.z 0 P.f G P.T

variable {Ω K : Set Plane} {F G : Stress} {T : ℝ} {P : EnergyData}

theorem stressMass_lt_top (hF : MemLp (Function.uncurry F) 2 (cylinder Ω 0 T)) :
    stressMass Ω F T < ⊤ :=
  (ENNReal.add_lt_top.mp (Disc.inputMass_lt_top (show MemLp (0 : Field) 2 (dx Ω) from MemLp.zero) hF)).2

theorem magnitude_measurable {μ : Measure (ℝ × Plane)}
    (hF : MemLp (Function.uncurry F) 2 μ) : AEStronglyMeasurable (magnitude F) μ :=
  (show Continuous matrixSize by unfold matrixSize; fun_prop).comp_aestronglyMeasurable
    hF.aestronglyMeasurable

theorem stressMass_eq_norm (hF : MemLp (Function.uncurry F) 2 (cylinder Ω 0 T)) :
    stressMass Ω F T = eLpNorm (magnitude F) 2 (cylinder Ω 0 T) ^ 2 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hm := magnitude_measurable hF
  rw [norm_two_sq hm, lintegral_prod _ (hm.eNorm.pow_const (2 : ℕ))]
  refine lintegral_congr fun t => lintegral_congr fun y => ?_
  have hn : 0 ≤ matrixSize (F t y) := Real.sqrt_nonneg _
  rw [magnitude, ← ofReal_norm, Real.norm_of_nonneg hn, ENNReal.ofReal_pow hn]

theorem gradient_le_mass (hG : MemLp (Function.uncurry G) 2 (cylinder Ω 0 T)) :
    eLpNorm (Function.uncurry G) 2 (cylinder Ω 0 T) ^ 2 ≤ stressMass Ω G T := by
  rw [stressMass_eq_norm hG]
  refine pow_le_pow_left₀ bot_le (eLpNorm_mono hG.aestronglyMeasurable fun p => ?_) 2
  rw [magnitude, Real.norm_of_nonneg (show 0 ≤ matrixSize (G p.1 p.2) from Real.sqrt_nonneg _)]
  exact Extension.norm_le_matrixSize _

private theorem admissible (hp : P.Valid K)
    (hG : MemLp (Function.uncurry G) 2 (cylinder (exterior K P.a) 0 P.T))
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ZeroTrace (exterior K P.a) (P.z t) (G t)) :
    EnergyTest.Admissible (exterior K P.a) P.T P.z G := by
  obtain ⟨_, _, _, _, _, hen, _, hsol, hweak, _⟩ := hp
  exact ⟨hen.1, hen.2.1, hG, hz, hsol, hweak⟩

/-- Specialize the shared linear testing theorem to zero body force. -/
theorem linearIdentity_of_testing (test : EnergyTest.Testing K) (hp : P.Valid K) :
    LinearIdentity K P := by
  dsimp only [LinearIdentity]
  intro G hG hz
  have had := admissible hp hG hz
  obtain ⟨ha, hh, hT, _, hf, _, _, _, _, hm⟩ := hp
  have hd (t : ℝ) : |P.h t| ≤ 1 := by
    have h := ShiftDrift.start_range hh t
    rw [abs_of_nonneg h.1]
    exact h.2
  exact test P.a ha P.T hT P.h hh.1.measurable hd P.z 0 P.f G had MemLp.zero hf
    (EnergyTest.forced_of_momentum hm) P.T ⟨hT.le, le_rfl⟩

/-- Young's inequality leaves one full dissipation term, with coefficient one
on the L² norm squared of the stress. -/
theorem endpoint (hp : P.Valid K) (ht : LinearIdentity K P)
    (hG : MemLp (Function.uncurry G) 2 (cylinder (exterior K P.a) 0 P.T))
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ZeroTrace (exterior K P.a) (P.z t) (G t)) :
    eLpNorm (P.z P.T) 2 (dx (exterior K P.a)) ^ 2 + stressMass (exterior K P.a) G P.T ≤
      inputMass (exterior K P.a) P.z₀ P.f P.T := by
  have had := admissible hp hG hz
  have hT := hp.2.2.1
  have hinit := hp.2.2.2.2.2.2.1
  have hb := EnergyTest.tested_bound had (s := P.T) ⟨hT.le, le_rfl⟩ (ht G hG hz)
    (c := 0) ENNReal.zero_ne_top (fun t y => ENNReal.ofReal (matrixSize (P.f t y) ^ 2)) (by
      intro t y
      rw [zero_mul, zero_add]
      apply ENNReal.ofReal_le_ofReal
      simp only [EnergyTest.rate, Pi.zero_apply, inner_zero_left]
      linarith only [EnergyTest.young_pair (P.f t y) (G t y)])
  rw [zero_mul, zero_mul, zero_add, EnergyTest.kinetic, EnergyTest.kinetic,
    eLpNorm_congr_ae hinit] at hb
  exact hb

theorem poincare_energy (ht : ∀ P : EnergyData, P.Valid K → LinearIdentity K P) :
    Poincare.EnergyBound K 1 := by
  intro P hp Ω G hG hz
  rw [ENNReal.ofReal_one, one_mul]
  exact (le_add_self).trans (endpoint hp (ht P hp) hG hz)

end Finn.EnergyUnique
