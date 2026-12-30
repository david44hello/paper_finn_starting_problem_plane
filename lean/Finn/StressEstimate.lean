-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fourth
public import Finn.Mixed
public import Finn.InitialEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StressEstimate

open EnergyUnique

variable {Ω : Set Plane} {w v : Flow} {G : Stress} {T B ε : ℝ} {u₀ : Field}

/-- One constant suffices for the mixed estimates and the fourth moment.
It does not depend on the obstacle radius, data, or time. -/
def uniform (B : ℝ) := 1 + 5 * B + 5 * ladyConstant.toReal ^ 2

theorem uniform_pos (hB : 1 ≤ B) : 0 < uniform B := by
  unfold uniform
  linarith [sq_nonneg ladyConstant.toReal]

def interaction (Ω : Set Plane) (v w : Flow) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (‖v t y‖ ^ 2 * ‖w t y‖ ^ 2) ∂dx Ω

theorem interaction_bound (hs : Mixed.WeightedEmbedding B) (hB : 1 ≤ B) (hfar : far ⊆ Ω)
    (hv : ∀ t ≥ 0, sizeX Ω (v t) ≤ ENNReal.ofReal ε)
    (hw : EnergyClass Ω w T) (hG : MemLp (Function.uncurry G) 2 (cylinder Ω 0 T))
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (w t) (G t))
    (hJ : combinedMass Ω w T < ⊤) :
    interaction Ω v w T ≤ ENNReal.ofReal
      (B * ε^2 * ((strainEnergy Ω w G T).toReal + (combinedMass Ω w T).toReal)) := by
  have hE := InitialEnergy.finite_strain Ω w G T hw hG
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ B * ε^2),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hE.ne, ENNReal.ofReal_toReal hJ.ne]
  exact Mixed.mixed_bound_of_weighted hs hfar hv hw.1 hG hz

theorem tensor_bound (hs : Mixed.WeightedEmbedding B) (hB : 1 ≤ B) (hfar : far ⊆ Ω)
    (hΩ : MeasurableSet Ω) (hi : Datum Ω u₀)
    (hv : ∀ t ≥ 0, sizeX Ω (v t) ≤ ENNReal.ofReal ε)
    (hw : EnergyClass Ω w T) (hG : MemLp (Function.uncurry G) 2 (cylinder Ω 0 T))
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (w t) (G t))
    (hJ : combinedMass Ω w T < ⊤) :
    inputMass Ω u₀ (nonlinearStress v w) T ≤ ENNReal.ofReal
      (uniform B * (initialSize Ω u₀ ^ 2 +
       ε ^ 2 * ((strainEnergy Ω w G T).toReal + (combinedMass Ω w T).toReal) +
       (strainEnergy Ω w G T).toReal ^ 2)) := by
  let E := strainEnergy Ω w G T
  let J := combinedMass Ω w T
  have hE : E < ⊤ := InitialEnergy.finite_strain Ω w G T hw hG
  have hsup : ∀ t ∈ Icc 0 T, eLpNorm (w t) 2 (dx Ω) ^ 2 ≤ E :=
    fun t ht => (le_biSup (fun t => eLpNorm (w t) 2 (dx Ω) ^ 2) ht).trans le_self_add
  have hl : (∫⁻ t in Ioo 0 T, eLpNorm (w t) 4 (dx Ω) ^ 4) ≤
      ENNReal.ofReal (ladyConstant.toReal^2 * E.toReal^2) := by
    have : SFinite (dx Ω) := by unfold dx; infer_instance
    have heq : (∫⁻ t in Ioo 0 T, eLpNorm (w t) 4 (dx Ω)^4) =
        eLpNorm (Function.uncurry w) 4 (cylinder Ω 0 T)^4 := by
      rw [norm_four_pow hw.1,lintegral_prod _ (hw.1.eNorm.pow_const (4:ℕ))]
      exact lintegral_congr_ae (hw.1.prodMk_left.mono fun _ h => norm_four_pow h)
    rw [heq, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ladyConstant_lt_top.ne,
      ENNReal.ofReal_toReal hE.ne, sq E, ← mul_assoc]
    exact (lady_spacetime hΩ hw.1 hG hz hE hsup).trans
      (mul_le_mul_right ((gradient_le_mass hG).trans le_add_self) _)
  have hm := interaction_bound hs hB hfar hv hw hG hz hJ
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hinit : eLpNorm u₀ 2 (dx Ω)^2 = ENNReal.ofReal (initialSize Ω u₀ ^ 2) := by
    rw [initialSize, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hi.1.eLpNorm_ne_top]
  let X := ε ^ 2 * (E.toReal + J.toReal)
  have hX : 0 ≤ X := by unfold X; positivity
  have hmix : interaction Ω v w T ≤ ENNReal.ofReal (B * X) := by
    simpa only [mul_assoc, X, E, J] using hm
  unfold inputMass
  rw [hinit]
  refine (add_le_add le_rfl ((Mixed.nonlinearStress_bound v hw.1).trans
    (mul_le_mul_right (add_le_add hmix hl) _))).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hB₀ hX) (by positivity),
    ← ENNReal.ofReal_ofNat (n:=5), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ uniform B * (initialSize Ω u₀^2 + X + E.toReal^2)
  unfold uniform
  have hD : 0 ≤ ladyConstant.toReal ^ 2 := sq_nonneg _
  linarith only [sq_nonneg E.toReal, hX, mul_nonneg hB₀ (sq_nonneg (initialSize Ω u₀)),
    mul_nonneg hB₀ (sq_nonneg E.toReal), mul_nonneg hD (sq_nonneg (initialSize Ω u₀)),
    mul_nonneg hD hX]

end Finn.StressEstimate
