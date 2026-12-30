-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Vorticity
public import Finn.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Spatial estimates common to Lemmas 5 and 9. All bounds are for the
actual zero-off-annulus coefficients on the whole plane. In particular
the integrals in the mean subtraction are finite. -/

/-- Cost of changing spatial exponent on the fixed annulus. -/
def factor (p r : ℝ≥0∞) := (dx annulus) univ ^ (1 / p.toReal - 1 / r.toReal)

variable {p r M N : ℝ≥0∞} {f g ρ : Scalar}

theorem factor_lt (hp : 1 ≤ p) (hpr : p ≤ r) (hr : r < ⊤) : factor p r < ⊤ := by
  let _ := finite_annulus
  apply ENNReal.rpow_lt_top_of_nonneg _ (measure_ne_top _ _)
  have hpos := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' (hpr.trans_lt hr).ne
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos (ENNReal.toReal_mono hr.ne hpr))

theorem change_exponent {E : Type} [NormedAddCommGroup E] {u : Plane → E}
    (hpr : p ≤ r) (hu : MemLp u r (dx annulus)) :
    eLpNorm u p (dx annulus) ≤ factor p r * eLpNorm u r (dx annulus) := by
  rw [mul_comm]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpr hu.aestronglyMeasurable

structure Bound (p : ℝ≥0∞) (f : Scalar) (M : ℝ≥0∞) : Prop where
  support : tsupport f ⊆ annulus
  mem : MemLp f p volume
  le : eLpNorm f p volume ≤ M

theorem on_annulus (hs : tsupport f ⊆ annulus) : annulus.indicator f = f := by
  ext y
  by_cases hy : y ∈ annulus
  · exact indicator_of_mem hy _
  · exact (indicator_of_notMem hy _).trans
      (image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))).symm

theorem norm_on_annulus (hs : tsupport f ⊆ annulus) :
    eLpNorm f p volume = eLpNorm f p (dx annulus) :=
  (congrArg (fun g => eLpNorm g p volume) (on_annulus hs).symm).trans
    (eLpNorm_indicator_eq_eLpNorm_restrict measurable_annulus.nullMeasurableSet)

theorem Bound.weaken (hf : Bound p f M) (h : M ≤ N) : Bound p f N :=
  ⟨hf.support, hf.mem, hf.le.trans h⟩

theorem Bound.local_le (hf : Bound p f M) : eLpNorm f p (dx annulus) ≤ M :=
  (norm_on_annulus hf.support).symm.le.trans hf.le

theorem Bound.one (hf : Bound p f M) (hp : 1 ≤ p) : Bound 1 f (factor 1 p * M) := by
  let _ := finite_annulus
  have hm : MemLp f p (dx annulus) := hf.mem.restrict annulus
  have h1 := hm.mono_exponent hp
  refine ⟨hf.support, ?_, ?_⟩
  · exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr
      ((norm_on_annulus hf.support).trans_lt h1.eLpNorm_lt_top)
  · rw [norm_on_annulus hf.support]
    exact (change_exponent hp hm).trans (mul_le_mul_right hf.local_le _)

theorem Bound.integrable (hf : Bound p f M) (hp : 1 ≤ p) : Integrable f :=
  memLp_one_iff_integrable.mp (hf.one hp).mem

theorem Bound.mass (hf : Bound p f M) (hp : 1 ≤ p) :
    (∫⁻ y, ‖f y‖ₑ) ≤ factor 1 p * M := by
  rw [← eLpNorm_one_eq_lintegral_eNorm hf.mem.aestronglyMeasurable]
  exact (hf.one hp).le

theorem Bound.mean (hf : Bound p f M) (hp : 1 ≤ p) :
    ‖∫ y, f y‖ₑ ≤ factor 1 p * M :=
  (eNorm_integral_le_lintegral_eNorm f).trans (hf.mass hp)

theorem Bound.add (hf : Bound p f M) (hg : Bound p g N) (hp : 1 ≤ p) :
    Bound p (f + g) (M + N) :=
  ⟨(tsupport_add _ _).trans (union_subset hf.support hg.support), hf.mem.add hg.mem,
    (eLpNorm_add_le hp).trans (add_le_add hf.le hg.le)⟩

theorem bump_bound (hr : UnitBump ρ) (c : ℝ) :
    Bound p (c • ρ) (‖c‖ₑ * eLpNorm ρ p volume) := by
  have hm : MemLp ρ p volume := hr.1.1.continuous.memLp_of_hasCompactSupport hr.1.2.1
  refine ⟨?_, hm.const_smul c, (eLpNorm_const_smul _ _ _ _).le⟩
  refine (closure_minimal ?_ (isClosed_tsupport ρ)).trans hr.1.2.2
  intro y hy
  by_contra hh
  exact hy (by simp [image_eq_zero_of_notMem_tsupport hh])

def bumpCost (ρ : Scalar) (p : ℝ≥0∞) := eLpNorm ρ p volume * factor 1 p

theorem bumpCost_lt (hr : UnitBump ρ) (hp : 1 ≤ p) (hfin : p < ⊤) : bumpCost ρ p < ⊤ :=
  ENNReal.mul_lt_top (hr.1.1.continuous.memLp_of_hasCompactSupport hr.1.2.1).eLpNorm_lt_top
    (factor_lt le_rfl hp hfin)

theorem Bound.center (hf : Bound p f M) (hr : UnitBump ρ) (hp : 1 ≤ p) :
    Bound p (centered f ρ) ((1 + bumpCost ρ p) * M) := by
  have hb := bump_bound (p := p) hr (∫ y, f y)
  change Bound p (f - (∫ y, f y) • ρ) _
  refine ⟨?_, hf.mem.sub hb.mem, (eLpNorm_sub_le hp).trans ?_⟩
  · exact (tsupport_sub _ _).trans (union_subset hf.support hb.support)
  rw [add_mul, one_mul, bumpCost, mul_assoc]
  refine add_le_add hf.le (hb.le.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_right (hf.mean hp) _

/-- Pass from a bound on the derivative band to an Lᵖ estimate in terms
of two annular data norms. No regularity outside the band is used. -/
theorem of_band {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {u : Plane → E} {w : Plane → G} {a b : ℝ}
    (hp : 1 ≤ p) (hs : tsupport f ⊆ band) (hm : AEStronglyMeasurable f (dx annulus))
    (hu : MemLp u p (dx annulus)) (hw : MemLp w p (dx annulus))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : ∀ y ∈ band, |f y| ≤ a * ‖u y‖ + b * ‖w y‖) :
    Bound p f (ENNReal.ofReal a * eLpNorm u p (dx annulus) +
      ENNReal.ofReal b * eLpNorm w p (dx annulus)) := by
  let U := fun y => ‖u y‖
  let W := fun y => ‖w y‖
  have hh : ∀ᵐ y ∂dx annulus, ‖f y‖ ≤ (a • U + b • W) y := by
    apply ae_of_all
    intro y
    by_cases hy : y ∈ band
    · exact he y hy
    · rw [image_eq_zero_of_notMem_tsupport (f := f) (fun h => hy (hs h)), norm_zero]
      exact add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _))
  have hl := ((hu.norm.const_smul a).add (hw.norm.const_smul b)).mono' hm hh
  have hsub := hs.trans band_subset
  refine ⟨hsub, ?_, ?_⟩
  · have hi := (memLp_indicator_iff_restrict measurable_annulus.nullMeasurableSet).mpr hl
    rwa [on_annulus hsub] at hi
  rw [norm_on_annulus hsub]
  refine (eLpNorm_mono_ae_real hm hh).trans ((eLpNorm_add_le hp).trans_eq ?_)
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg ha,
    Real.eNorm_of_nonneg hb]
  unfold U W
  rw [eLpNorm_norm _ hu.aestronglyMeasurable, eLpNorm_norm _ hw.aestronglyMeasurable]

end Finn.FarSource
