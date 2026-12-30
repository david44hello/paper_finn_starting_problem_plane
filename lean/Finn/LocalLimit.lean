-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Entire
public import Finn.Escape

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.LocalLimit

/-- Uniform convergence on every bounded part of the fluid domain. -/
def Local (Ω : Set Plane) (v : ℕ → Field) (U : Field) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ y ∈ Ω, radius y ≤ R → ‖v n y - U y‖ < ε

/-- Both terms in the spatial X norm depend only on the exterior a.e. class
when the whole far region lies in the fluid. -/
theorem sizeX_congr {Ω : Set Plane} {U V : Field} (hfar : far ⊆ Ω)
    (hUV : U =ᵐ[dx Ω] V) : sizeX Ω U = sizeX Ω V := by
  have hn : U =ᵐ[dx (near Ω)] V :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hUV
  have hf : U =ᵐ[dx far] V := ae_restrict_of_ae_restrict_of_subset hfar hUV
  unfold sizeX xSlice
  refine congrArg₂ (· + ·) (eLpNorm_congr_ae ?_) (eLpNorm_congr_ae ?_)
  · filter_upwards [hn] with y hy
    rw [hy]
  · filter_upwards [hf] with y hy
    rw [hy]

private theorem wake_bound_ae {Ω : Set Plane} {U : Field} {M : ℝ} (hM : 0 ≤ M)
    (hU : sizeX Ω U ≤ ENNReal.ofReal M) :
    ∀ᵐ y ∂volume, 2 ≤ radius y → wake y * ‖U y‖ ≤ M := by
  have h : eLpNormEssSup (fun y => wake y * ‖U y‖) (dx far) ≤ ENNReal.ofReal M :=
    eLpNormEssSup_le_eLpNorm_top.trans (le_add_self.trans hU)
  refine ae_imp_of_ae_restrict (s := far) (p := fun y => wake y * ‖U y‖ ≤ M) ?_
  filter_upwards [eNorm_ae_le_eLpNormEssSup (fun y => wake y * ‖U y‖) (dx far)] with y hy
  have hb := hy.trans h
  rw [Real.eNorm_eq_ofReal_abs] at hb
  exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff hM).mp hb)

/-- The common X bound prevents loss of uniform convergence along the wake. -/
theorem uniform {Ω : Set Plane} {v : ℕ → Field} {U : Field} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ n, sizeX Ω (v n) ≤ ENNReal.ofReal M)
    (hU : sizeX Ω U ≤ ENNReal.ofReal M)
    (hm : ∀ n, AEStronglyMeasurable (v n) (dx Ω))
    (hmU : AEStronglyMeasurable U (dx Ω)) (hl : Local Ω v U) :
    Tendsto (fun n => eLpNorm (v n - U) ⊤ (dx Ω)) atTop (𝓝 0) := by
  classical
  -- Use a scalar difference on the plane with a pointwise tail for Finn.escape.
  let d : ℕ → Plane → ℝ := fun n y =>
    if y ∈ Ω ∧ (radius y < 2 ∨ wake y * ‖v n y - U y‖ ≤ 2 * M)
    then ‖v n y - U y‖ else 0
  have h2M : 0 ≤ 2 * M := by positivity
  have htail : ∀ n y, 2 ≤ radius y → wake y * |d n y - 0| ≤ 2 * M := by
    intro n y hy
    rw [sub_zero]
    dsimp only [d]
    split
    next h =>
      rw [abs_norm]
      exact h.2.resolve_left (not_lt.mpr hy)
    next => simpa only [abs_zero, mul_zero] using h2M
  have hlocal : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ y, radius y ≤ R → |d n y - 0| < ε := by
    intro R hR ε hε
    filter_upwards [hl R hR ε hε] with n hn
    intro y hy
    rw [sub_zero]
    dsimp only [d]
    split
    next h =>
      rw [abs_norm]
      exact hn y h.1 hy
    next => simpa only [abs_zero] using hε
  have hglobal := Finn.escape (2 * M) h2M d (fun _ _ => 0) htail hlocal
  have heq (n : ℕ) : ∀ᵐ y ∂volume, y ∈ Ω → d n y = ‖v n y - U y‖ := by
    filter_upwards [wake_bound_ae hM (hv n), wake_bound_ae hM hU] with y hyv hyU
    intro hy
    refine ite_eq_left ⟨hy, or_iff_not_imp_left.mpr fun hr => ?_⟩
    have hr' := le_of_not_gt hr
    have hw : 0 ≤ wake y := add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    calc
      wake y * ‖v n y - U y‖ ≤ wake y * (‖v n y‖ + ‖U y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw
      _ ≤ 2 * M := by
        rw [mul_add, two_mul]
        exact add_le_add (hyv hr') (hyU hr')
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  filter_upwards [hglobal δ (ENNReal.ofReal_pos.mp hδ)] with n hn
  have hd := (hm n).sub hmU
  rw [eLpNorm_exponent_top hd]
  refine le_trans (eLpNormEssSup_le_of_ae_bound ?_) hδε.le
  -- The norm inequality is null measurable for dx Ω even for arbitrary Ω.
  have hs : NullMeasurableSet {y | ‖(v n - U) y‖ ≤ δ} (dx Ω) :=
    hd.norm.nullMeasurableSet_le aestronglyMeasurable_const
  apply (ae_restrict_iff₀ hs).mpr
  filter_upwards [heq n] with y hy
  intro hyΩ
  have h := hn y
  rw [sub_zero, hy hyΩ, abs_norm] at h
  exact h.le

end Finn.LocalLimit
