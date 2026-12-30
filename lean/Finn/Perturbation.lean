-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Energy
public import Finn.SpaceTime
public import Finn.Restart

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-! Section 6. The real quantities used in the continuity argument are finite
because the input estimates are on the extended norms, with a finite bound.
The local energy inequality, construction of the perturbation and smoothing
estimates are separate from the bootstrap below. -/

def initialSize (Ω : Set Plane) (u₀ : Field) : ℝ := (eLpNorm u₀ 2 (dx Ω)).toReal
def fourth (Ω : Set Plane) (w : Flow) (t : ℝ) : ℝ :=
  if eLpNorm (w t) 4 (dx Ω) = ⊤ then 1 else (eLpNorm (w t) 4 (dx Ω)).toReal ^ 4

def nonlinearStress (v w : Flow) : Stress :=
  fun t => -tensor (v t) (w t) - tensor (w t) (v t) - tensor (w t) (w t)

def strainEnergy (Ω : Set Plane) (w : Flow) (G : Stress) (T : ℝ) : ℝ≥0∞ :=
  (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (w t) 2 (dx Ω) ^ 2) +
  ∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (matrixSize (G t y) ^ 2) ∂dx Ω

def combinedMass (Ω : Set Plane) (w : Flow) (T : ℝ) : ℝ≥0∞ :=
  localMass Ω w T + wakeMass w T

/-- The local estimates to be supplied by energy testing, the Sobolev and
Ladyzhenskaya inequalities, and the restart construction. -/
structure PerturbationBounds (K : Set Plane) (a : ℝ) (h : ℝ → ℝ)
    (u₀ : Field) (v w : Flow) (ε D : ℝ) (G : Stress) : Prop where
  valid : ∀ T > 0, (EnergyData.mk a h T u₀ w (nonlinearStress v w)).Valid K
  gradient : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ZeroTrace (exterior K a) (w t) (G t)
  finite : ∀ T ≥ 0, strainEnergy (exterior K a) w G T < ⊤
  continuous : ContinuousOn (fun T => (strainEnergy (exterior K a) w G T).toReal) (Ici 0)
  initial : (strainEnergy (exterior K a) w G 0).toReal = initialSize (exterior K a) u₀ ^ 2
  testing : ∀ T > 0, let Ω := exterior K a
                       let E := (strainEnergy Ω w G T).toReal
                       let J := (combinedMass Ω w T).toReal
                       E ≤ 2 * initialSize Ω u₀ ^ 2 + D * ε ^ 2 * (E + J)
  tensor_bound : ∀ T > 0, let Ω := exterior K a
                            let E := (strainEnergy Ω w G T).toReal
                            let J := (combinedMass Ω w T).toReal
                            inputMass Ω u₀ (nonlinearStress v w) T ≤
                              ENNReal.ofReal (D * (initialSize Ω u₀ ^ 2 + ε ^ 2 * (E + J) + E ^ 2))
  finite_fourth : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), MemLp (w t) 4 (dx (exterior K a))
  local_fourth : LocallyIntegrableOn (fourth (exterior K a) w) (Ici 0)
  fourth_bound : ∀ T ≥ 0, (∫ s in (0 : ℝ)..T, fourth (exterior K a) w s) ≤
    D * (strainEnergy (exterior K a) w G T).toReal ^ 2
  restart : ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ Restart.LocalSmoothing ENNReal.ofReal
    (fourth (exterior K a) w) (fun t => eLpNorm (w t) ⊤ (dx (exterior K a))) δ C

/-- Uniform convergence is stable under an error tending to zero in the
essential supremum, with no integrability condition at early times. -/
theorem uniform_add {Ω : Set Plane} {v w : Flow} {U : Field}
    (hv : UniformLimit Ω v U)
    (hw : Tendsto (fun t => eLpNorm (w t) ⊤ (dx Ω)) atTop (𝓝 0)) :
    UniformLimit Ω (v + w) U := by
  unfold UniformLimit at *
  have h := hv.add hw
  rw [add_zero] at h
  refine tendsto_const_nhds.squeeze h (fun _ => bot_le) ?_
  intro t
  simp only [Pi.add_apply, add_sub_right_comm (v t) (w t) U]
  exact eLpNorm_add_le (by simp)

/-- Transport the uniform energy bound through the spacetime estimate
and the L⁴ restart, with constants independent of the solution and time. -/
theorem perturbation_decay {K : Set Plane} (st : SpaceTimeEstimate K)
    {D : ℝ} (hD : 0 < D) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    ∀ a h u₀ v w ε G, PerturbationBounds K a h u₀ v w ε D G →
      0 < initialSize (exterior K a) u₀ → ε ∈ Icc 0 δ →
      ε * initialSize (exterior K a) u₀ ≤ c →
      Tendsto (fun t => eLpNorm (w t) ⊤ (dx (exterior K a))) atTop (𝓝 0) := by
  obtain ⟨B, hB, hst⟩ := st
  let C := D + B * D
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨δ, hδ, c, hc, hboot⟩ := Energy.bounded_energy C hC
  refine ⟨δ, c, hδ, hc, ?_⟩
  intro a h u₀ v w ε G hp hd hε hsmall
  let Ω := exterior K a
  let d := initialSize Ω u₀
  let E := fun T => (strainEnergy Ω w G T).toReal
  let J := fun T => (combinedMass Ω w T).toReal
  have hE : ∀ T, 0 ≤ E T := fun _ => ENNReal.toReal_nonneg
  have hJ : ∀ T, 0 ≤ J T := fun _ => ENNReal.toReal_nonneg
  have hE0 : E 0 = d ^ 2 := hp.initial
  have hEest : ∀ T ≥ 0, E T ≤ 2 * d ^ 2 + C * ε ^ 2 * (E T + J T) := by
    intro T hT
    rcases hT.eq_or_lt with h0|hpos
    · subst T
      have hnn := mul_nonneg (mul_nonneg hC.le (sq_nonneg ε)) (add_nonneg (hE 0) (hJ 0))
      linarith [sq_nonneg d]
    · exact (hp.testing T hpos).trans (by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hB.le hD.le))
            (sq_nonneg ε)) (add_nonneg (hE T) (hJ T))))
  have hJest : ∀ T ≥ 0, J T ≤ C * (d ^ 2 + ε ^ 2 * (E T + J T) + E T ^ 2) := by
    intro T hT
    have hsum : 0 ≤ d ^ 2 + ε ^ 2 * (E T + J T) + E T ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg d) (mul_nonneg (sq_nonneg ε)
        (add_nonneg (hE T) (hJ T)))) (sq_nonneg _)
    rcases hT.eq_or_lt with h0|hpos
    · subst T
      have hz : J 0 = 0 := by simp [J, combinedMass, localMass, wakeMass]
      exact hz.le.trans (mul_nonneg hC.le hsum)
    · have hmass := (hst _ (hp.valid T hpos)).trans
        (mul_le_mul_right (hp.tensor_bound T hpos) (ENNReal.ofReal B))
      rw [← ENNReal.ofReal_mul hB.le] at hmass
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
      rw [ENNReal.toReal_ofReal (mul_nonneg hB.le (mul_nonneg hD.le hsum)), ← mul_assoc] at hreal
      exact hreal.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) hsum)
  have henergy := hboot d hd ε hε hsmall E J (fun T _ => hE T) (fun T _ => hJ T)
    hp.continuous hE0 hEest hJest
  have hfourth : ∀ t ≥ 0, 0 ≤ fourth Ω w t := fun t _ => by unfold fourth; split <;> positivity
  obtain ⟨hg, hη⟩ := Energy.integrableOn_and_tendsto_eta (fun T _ => hE T) henergy
    hfourth hp.local_fourth hp.fourth_bound
  obtain ⟨r, L, hr, _, hL, hlocal⟩ := hp.restart
  exact Restart.tendsto_out_ennreal (hg.mono_set Ioi_subset_Ici_self)
    (fun s hs => hfourth s hs.le) hr hL hη hlocal

end Finn
