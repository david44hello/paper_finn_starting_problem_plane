-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceExterior

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Tested pressure-free equation and estimates on the very same coefficients.
The time quantifier on the stress terms reflects product measurability. -/

def velocityNorm (r : ℝ≥0∞) (v : Flow) (s : ℝ) := eLpNorm (v s) r (dx annulus)

structure Equations (I : Set ℝ) (ζ ρ : Scalar) (h : Speed) (v : Flow) (F : Stress)
    (ψ : ℝ → Scalar) (B : Flow) : Prop where
  mask : Mask ζ
  bump : UnitBump ρ
  solenoidal : ∀ s ∈ I, Solenoidal univ (cutVelocity ζ v ψ s)
  far : ∀ s ∈ I, ∀ y ∈ Finn.far, cutVelocity ζ v ψ s y = v s y
  curl : ∀ s ∈ I, ∀ g, SmoothTest univ g →
    (∫ y, curlTerm (v s y) (ζ * g) y) =
      ∫ y, curlTerm (cutVelocity ζ v ψ s y) g y - cutError ζ v ψ s y * g y
  mass : ∀ s ∈ I, m ζ v ψ s = -(∫ y, curlTerm (v s y) ζ y ∂dx annulus)
  mean : ∀ η, TimeTest I η →
    Integrable (fun s => η s * gHat ζ h v F s - deriv η s * m ζ v ψ s) ∧
    (∫ s, η s * gHat ζ h v F s - deriv η s * m ζ v ψ s) = 0
  corrected : ∀ f, ScalarTest I f → IteratedZero (wBalance ζ ρ h v F ψ f)
  positive : ∀ f, ScalarTest I f → IteratedZero (positiveBalance ζ ρ h v F ψ B f)

/-- Pointwise in s. The two norm inputs are local, even for the forcing. -/
structure System (I : Set ℝ) (ζ ρ : Scalar) (h : Speed) (v : Flow) (F : Stress)
    (ψ : ℝ → Scalar) (B : Flow) (p r C : ℝ≥0∞) : Prop
    extends Equations I ζ ρ h v F ψ B where
  velocity : ∀ s ∈ I, VelocityBounds ζ ρ v ψ s p (C * velocityNorm r v s)
  stress : ∀ᵐ s : ℝ, s ∈ I → StressBounds ζ ρ h v F ψ B s p
    (C * (velocityNorm r v s + tensorNorm annulus (F s) p))

variable {Ω : Set Plane} {I : Set ℝ} {p r S C : ℝ≥0∞} {ζ ρ : Scalar} {h : Speed}
  {v : Flow} {F : Stress} {ψ : ℝ → Scalar} {s D : ℝ}

theorem Potential.mem (hs : Potential r S (v s) (ψ s)) (hr : 1 ≤ r)
    (hS : S < ⊤) (hv : MemLp (v s) r (dx annulus)) :
    MemLp (ψ s) r (dx annulus) :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hr).ne').mpr
    (hs.poincare.trans_lt (ENNReal.mul_lt_top hS hv.eLpNorm_lt_top))

theorem exterior_equations {l : ℝ≥0∞} {B : Flow} (hz : Mask ζ) (hr : UnitBump ρ)
    (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hΩ : MeasurableSet Ω)
    (hl : 1 ≤ l) (hv : ∀ s ∈ I, MemLp (v s) l (dx Ω))
    (hs : ∀ s ∈ I, Potential r S (v s) (ψ s))
    (hb : ∀ᵐ s : ℝ, s ∈ I → DivPrimitive (b₀' ζ ρ h v F s) (B s)) :
    Equations I ζ ρ h v F ψ B := by
  have hw (s : ℝ) (hi : s ∈ I) : Stream (extend Ω v s) (ψ s) :=
    (hs s hi).stream ho hΩ hl (hv s hi)
  have ha : Streams I (extend Ω v) ψ := ae_of_all _ hw
  have he := extend_momentum hm hΩ
  have hB : ∀ᵐ s : ℝ, s ∈ I → DivPrimitive (b₀' ζ ρ h (extend Ω v) F s) (B s) := by
    simpa only [b₀', extend_zero hz ho] using hb
  refine ⟨hz, hr, ?_, fun _ _ _ hy => hz.outer_tilde _ _ (lt_of_lt_of_le (by norm_num) hy),
    ?_, fun s hi => mass_annulus hz ho (hw s hi), ?_, ?_, ?_⟩
  · intro s hi
    rw [← extend_cutVelocity hz ho]
    exact tilde_solenoidal hz (hw s hi)
  · intro s hi g hg
    rw [← extend_curl hz ho hg, ← extend_cutVelocity hz ho, ← extend_error hz ho]
    exact cut_curl hz (hw s hi) hg
  · intro η ht
    simpa only [gHat, extend_zero hz ho, extend_mass hz ho] using mean_identity he ho hz ha ht
  · intro f hf
    rw [← extend_w hz ho]
    exact w_equation he ho hz hr ha hf
  · intro f hf
    rw [← extend_positive hz ho]
    exact positive_equation he ho hz hr ha hB hf

theorem system {l : ℝ≥0∞} (hc : Cutoff ζ D) (hr : UnitBump ρ) (he : Exponents p r)
    (hS : S < ⊤) (B : Bogovskii p)
    (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hΩ : MeasurableSet Ω)
    (hl : 1 ≤ l) (hu₀ : ∀ s ∈ I, MemLp (v s) l (dx Ω)) (hh : ∀ s ∈ I, |h s| ≤ 1)
    (hs : ∀ s ∈ I, Potential r S (v s) (ψ s))
    (hv : ∀ s ∈ I, MemLp (v s) r (dx annulus))
    (hf : ∀ᵐ s : ℝ, s ∈ I → AEStronglyMeasurable (F s) (dx annulus) ∧
      MemLp (fun y => matrixSize (F s y)) p (dx annulus)) :
    System I ζ ρ h v F ψ (primitive B ζ ρ h v F) p r (cost B ρ D r S) := by
  have hz := hc.mask
  have hu (s : ℝ) (hi : s ∈ I) :=
    raw_velocity hc he (hv s hi) ((hs s hi).mem (he.one.trans he.le) hS (hv s hi))
      (hs s hi).poincare
  have ht : ∀ᵐ s : ℝ, s ∈ I → StressBounds ζ ρ h v F ψ (primitive B ζ ρ h v F) s p
      (cost B ρ D r S * (velocityNorm r v s + tensorNorm annulus (F s) p)) := by
    filter_upwards [hf] with s hsf
    intro hi
    have ht := raw_stress (S := S) hc he (hh s hi) (hv s hi) (hsf hi).1 (hsf hi).2
    rw [cost, mul_assoc, mul_assoc]
    exact ht.correct ((hu s hi).error.weaken (mul_le_mul_right le_self_add _))
      hr he.one (hh s hi) B
  have hB : ∀ᵐ s : ℝ, s ∈ I → DivPrimitive (b₀' ζ ρ h v F s) (primitive B ζ ρ h v F s) := by
    filter_upwards [ht] with s hst using fun hi => (hst hi).primitive
  refine ⟨exterior_equations hz hr hm ho hΩ hl hu₀ hs hB, ?_, ht⟩
  intro s hi
  rw [cost, mul_assoc, mul_assoc]
  exact ((hu s hi).correct hr he.one).weaken (le_mul_of_one_le_left' le_self_add)

end Finn.FarSource
