-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceForce

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! The whole-plane velocity in the tested equation has the required
spatial exponent. No control of the original velocity inside the body is
needed. The same argument supplies the energy bound at time zero. -/

variable {ζ φ : Scalar} {Ω : Set Plane} {u : Field} {p r S : ℝ≥0∞}

def rotationCost (ζ : Scalar) (p r S : ℝ≥0∞) :=
  eLpNorm (Geometry.streamVelocity ζ) ⊤ volume * (factor p r * S)

theorem rotationCost_lt (hz : Mask ζ) (he : Exponents p r) (hS : S < ⊤) :
    rotationCost ζ p r S < ⊤ :=
  ENNReal.mul_lt_top hz.rot_bounded.eLpNorm_lt_top
    (ENNReal.mul_lt_top (factor_lt he.one he.le he.finite) hS)

theorem tilde_eq (hz : Mask ζ) (ho : outside ⊆ Ω) :
    tilde ζ u φ = ζ • Ω.indicator u - annulus.indicator φ • Geometry.streamVelocity ζ := by
  funext y
  have hv : ζ y • Ω.indicator u y = ζ y • u y := by
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]
    simp [zero_off hz ho hy]
  change ζ y • u y - φ y • Geometry.streamVelocity ζ y =
    ζ y • Ω.indicator u y - annulus.indicator φ y • Geometry.streamVelocity ζ y
  rw [hv]
  by_cases hy : y ∈ annulus
  · rw [indicator_of_mem hy]
  have hr : y ∉ tsupport (Geometry.streamVelocity ζ) :=
    fun h => hy (band_subset (hz.rot_support h))
  simp [image_eq_zero_of_notMem_tsupport hr]

theorem tilde_le (hz : Mask ζ) (ho : outside ⊆ Ω) (hm : MeasurableSet Ω)
    (he : Exponents p r) (hu : MemLp u p (dx Ω)) (hφ : MemLp φ r (dx annulus))
    (hs : Potential r S u φ) :
    MemLp (tilde ζ u φ) p volume ∧
    eLpNorm (tilde ζ u φ) p volume ≤
      eLpNorm u p (dx Ω) + rotationCost ζ p r S * eLpNorm u r (dx annulus) := by
  let _ := finite_annulus
  have hv : MemLp (Ω.indicator u) p volume :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hu
  have hw : MemLp (annulus.indicator φ) p volume :=
    (memLp_indicator_iff_restrict measurable_annulus.nullMeasurableSet).mpr
      (hφ.mono_exponent he.le)
  have ha : MemLp (ζ • Ω.indicator u) p volume := hz.bounded.smul hv
  rw [tilde_eq hz ho]
  refine ⟨ha.sub (hw.smul hz.rot_bounded), (eLpNorm_sub_le he.one).trans (add_le_add ?_ ?_)⟩
  · rw [dx, ← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
    exact eLpNorm_mono ha.aestronglyMeasurable fun y => by
      change ‖ζ y • Ω.indicator u y‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (hz.range y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz.range y).2
  refine (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos p
    (zero_lt_one.trans_le he.one)).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurable_annulus.nullMeasurableSet,
    rotationCost, mul_comm, mul_assoc, mul_assoc]
  exact mul_le_mul_right ((change_exponent he.le hφ).trans (mul_le_mul_right hs.poincare _)) _

end Finn.FarSource
