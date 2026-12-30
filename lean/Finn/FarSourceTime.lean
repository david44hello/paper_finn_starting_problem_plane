-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Lemma 9, bounds on the time integrals of the squared spatial norms.
These are iterated nonnegative integrals, so the slice estimates can be
used without imposing any choice of space-time representative on the
divergence solver. -/

def mixedTwo (T : ℝ) (f : ℝ → Scalar) :=
  (∫⁻ s in Ioo 0 T, eLpNorm (f s) 2 volume ^ 2) ^ (1/2 : ℝ)

variable {K : Set Plane} {P : EnergyData} {ζ ρ : Scalar} {ψ : ℝ → Scalar}
  {c : Coefficients} {S C : ℝ≥0∞}

theorem mixed_le {T : ℝ} {f : ℝ → Scalar} {g : ℝ → ℝ≥0∞} (hC : C < ⊤)
    (h : ∀ᵐ s : ℝ, s ∈ Ioo 0 T → Bound 2 (f s) (C * g s)) :
    mixedTwo T f ≤ C * (∫⁻ s, g s ^ 2) ^ (1/2 : ℝ) := by
  rw [mixedTwo, one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
    ENNReal.rpow_inv_rpow (by norm_num), ← lintegral_const_mul' _ _ (by finiteness)]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioo 0 T) _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioo] with s hs hi
  exact (pow_le_pow_left (hs hi).le 2).trans_eq (mul_pow _ _ _)

theorem EnergyBounds.mixed (hc : EnergyBounds K P c C) (hp : P.Valid K) (hC : C < ⊤) :
    mixedTwo P.T c.error ≤ C * localMass (exterior K P.a) P.z P.T ^ (1/2 : ℝ) ∧
    (∀ i j, mixedTwo P.T (c.second i j) ≤
      C * localMass (exterior K P.a) P.z P.T ^ (1/2 : ℝ)) ∧
    ∀ i, mixedTwo P.T (c.first i) ≤ C * Split.size K P := by
  have hv := ENNReal.rpow_le_rpow (Extension.annulusNorm_sq_le K P)
    (by norm_num : (0 : ℝ) ≤ 1/2)
  refine ⟨(mixed_le (g := Extension.annulusNorm K P) hC
    (ae_of_all _ fun s hi => (hc.velocity s hi).error)).trans (mul_le_mul_right hv _),
    fun i j => (mixed_le (g := Extension.annulusNorm K P) hC
      (ae_of_all _ fun s hi => (hc.velocity s hi).second i j)).trans (mul_le_mul_right hv _), ?_⟩
  intro i
  exact (mixed_le (g := Extension.profile K P) hC
    (hc.first.mono fun _ hf hi => hf hi i)).trans (mul_le_mul_right (Extension.profile_le hp) _)

structure EnergyResult (K : Set Plane) (P : EnergyData) (ζ ρ : Scalar) (ψ : ℝ → Scalar)
    (B : Flow) (S C : ℝ≥0∞) : Prop
    extends System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 C where
  profiles : EnergyBounds K P (coefficients ζ ρ P.h P.z P.f ψ B) C
  forward : ∀ s ∈ Ioo 0 P.T, cutForce ζ P.f s = Extension.forward (exterior K P.a) P.T ζ P.f s
  initialConstant : 1 + rotationCost ζ 2 2 S < ⊤
  initialMem : MemLp (cutVelocity ζ P.z ψ 0) 2 volume
  initialLe : eLpNorm (cutVelocity ζ P.z ψ 0) 2 volume ≤
    (1 + rotationCost ζ 2 2 S) * eLpNorm P.z₀ 2 (dx (exterior K P.a))
  initialError : VelocityBounds ζ ρ P.z ψ 0 2 (C * eLpNorm P.z₀ 2 (dx (exterior K P.a)))

/-- Same tested system, now with local and global L² profiles and
the initial estimates. The constants are independent of a and T. -/
theorem lemma9 (b : Bogovskii 2) (hS : S < ⊤) :
    ∃ ζ ρ, ∃ C : ℝ, 0 < C ∧ ∀ {K} {P : EnergyData}, Body K → P.Valid K →
      ∀ ψ : ℝ → Scalar, (∀ s ∈ Icc 0 P.T, Potential 2 S (P.z s) (ψ s)) →
        EnergyResult K P ζ ρ ψ (primitive b ζ ρ P.h P.z P.f) S (ENNReal.ofReal C) := by
  obtain ⟨ζ, ρ, D, hc, hr, C, hC, hle⟩ := fixed_data b two_two hS
  refine ⟨ζ, ρ, C, hC, ?_⟩
  intro K P hK hp ψ hs
  have he := energy_system hK hp hc hr b hS hs hle
  obtain ⟨hm, hu, hq⟩ := initial hK hp hc hr b hS (hs 0 (left_mem_Icc.mpr hp.2.2.1.le)) hle
  exact ⟨he, he.energy hK hp, fun _ => forward_eq hc.mask hK hp,
    ENNReal.add_lt_top.mpr ⟨by simp, rotationCost_lt hc.mask two_two hS⟩, hm, hu, hq⟩

end Finn.FarSource
