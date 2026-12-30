-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn

def near (Ω : Set Plane) : Set Plane := Ω ∩ {y | radius y < 2}

def far : Set Plane := {y : Plane | 2 ≤ radius y}

/-- Spatial part of the X norm, with the essential supremum on the wake. -/
def xSlice (Ω : Set Plane) (f : Plane → ℝ) : ℝ≥0∞ :=
  eLpNorm f 6 (volume.restrict (near Ω)) +
    eLpNorm (fun y => wake y * f y) ⊤ (volume.restrict far)

/-- Spatial part of the Z norm for a tensor magnitude. -/
def zSlice (Ω : Set Plane) (f : Plane → ℝ) : ℝ≥0∞ :=
  eLpNorm f 3 (volume.restrict (near Ω)) +
    eLpNorm (fun y => wake y ^ 2 * f y) ⊤ (volume.restrict far)

/-- Equation (11) for a spatial slice. Mathlib's positive-exponent Hölder inequality
also covers the case of an infinite norm, so no finiteness assumptions are needed. -/
theorem zSlice_mul_le (Ω : Set Plane) (f g : Plane → ℝ) :
    zSlice Ω (f * g) ≤ xSlice Ω f * xSlice Ω g := by
  have : ENNReal.HolderTriple 6 6 3 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hnear : eLpNorm (f * g) 3 (volume.restrict (near Ω)) ≤
      eLpNorm f 6 (volume.restrict (near Ω)) * eLpNorm g 6 (volume.restrict (near Ω)) :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (by norm_num : (0 : ℝ≥0∞) < 3)
  have hfar : eLpNorm (fun y => wake y ^ 2 * (f * g) y) ⊤ (volume.restrict far) ≤
      eLpNorm (fun y => wake y * f y) ⊤ (volume.restrict far) *
        eLpNorm (fun y => wake y * g y) ⊤ (volume.restrict far) := by
    simp only [Pi.mul_apply, sq, mul_mul_mul_comm (wake _) (wake _)]
    exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos
      (φ := fun y => wake y * f y) (f := fun y => wake y * g y) ⊤ (by simp)
  refine (add_le_add hnear hfar).trans ?_
  unfold xSlice
  rw [add_mul]
  exact add_le_add (mul_le_mul_right le_self_add _)
    (mul_le_mul_right le_add_self _)

theorem xSlice_add_le (Ω : Set Plane) (f g : Plane → ℝ) :
    xSlice Ω (f + g) ≤ xSlice Ω f + xSlice Ω g := by
  have h : (fun y => wake y * (f + g) y) =
      (fun y => wake y * f y) + (fun y => wake y * g y) := by
    ext y
    exact mul_add _ _ _
  unfold xSlice
  rw [h, add_add_add_comm]
  exact add_le_add (eLpNorm_add_le (by norm_num)) (eLpNorm_add_le le_top)

/-- A pointwise majorant can also be used for a tensor difference in Section 5. -/
theorem zSlice_mono_ae (Ω : Set Plane) {f g : Plane → ℝ}
    (hf : AEStronglyMeasurable f volume) (h : ∀ᵐ y, |f y| ≤ g y) :
    zSlice Ω f ≤ zSlice Ω g := by
  have hw : Measurable (fun y => wake y ^ 2) := by unfold wake; fun_prop
  unfold zSlice
  refine add_le_add (eLpNorm_mono_ae_real hf.restrict ?_)
    (eLpNorm_mono_ae_real (hw.aestronglyMeasurable.mul hf.restrict) ?_)
  · simpa only [Real.norm_eq_abs] using ae_restrict_of_ae (s := near Ω) h
  · filter_upwards [ae_restrict_of_ae h] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (wake y))]
    exact mul_le_mul_of_nonneg_left hy (sq_nonneg (wake y))

/-- Apply with `f, g` the two velocity magnitudes, `d` the magnitude of their
difference and `H` the magnitude of the difference of their tensor squares. -/
theorem zSlice_le_of_le_add_mul (Ω : Set Plane) (f g d : Plane → ℝ) {H : Plane → ℝ}
    (hH : AEStronglyMeasurable H volume) (h : ∀ᵐ y, |H y| ≤ (f y + g y) * d y) :
    zSlice Ω H ≤ (xSlice Ω f + xSlice Ω g) * xSlice Ω d :=
  (zSlice_mono_ae Ω (g := (f + g) * d) hH h).trans <|
    (zSlice_mul_le Ω (f + g) d).trans (mul_le_mul_left (xSlice_add_le Ω f g) _)

private theorem weight_smul (w : Plane → ℝ) (c : ℝ) (f : Plane → ℝ) :
    (fun y => w y * (c • f) y) = c • (fun y => w y * f y) :=
  funext fun y => mul_left_comm (w y) c (f y)

theorem xSlice_smul (Ω : Set Plane) (c : ℝ) (f : Plane → ℝ) :
    xSlice Ω (c • f) = ‖c‖ₑ * xSlice Ω f := by
  unfold xSlice
  rw [weight_smul wake, eLpNorm_const_smul, eLpNorm_const_smul, mul_add]

theorem zSlice_smul (Ω : Set Plane) (c : ℝ) (f : Plane → ℝ) :
    zSlice Ω (c • f) = ‖c‖ₑ * zSlice Ω f := by
  unfold zSlice
  rw [weight_smul (fun y => wake y ^ 2), eLpNorm_const_smul, eLpNorm_const_smul, mul_add]

/-- Scaling in pointwise notation, including negative and zero constants. -/
theorem xSlice_const_mul (Ω : Set Plane) (c : ℝ) (f : Plane → ℝ) :
    xSlice Ω (fun y => c * f y) = ENNReal.ofReal |c| * xSlice Ω f := by
  rw [← Real.eNorm_eq_ofReal_abs]
  exact xSlice_smul Ω c f

namespace WakeProduct

section Time

variable {ι : Type*} (Ω : Set Plane) (f g : ι → Plane → ℝ)

/-- Equation (11) with the outer time supremum. -/
theorem iSup_zSlice_mul_le :
    (⨆ t, zSlice Ω (f t * g t)) ≤ (⨆ t, xSlice Ω (f t)) * (⨆ t, xSlice Ω (g t)) := by
  refine iSup_le fun t => (zSlice_mul_le Ω (f t) (g t)).trans ?_
  exact mul_le_mul' (le_iSup (fun s => xSlice Ω (f s)) t) (le_iSup (fun s => xSlice Ω (g s)) t)

/-- The three quantities scaled in Proposition 7, for nonnegative scale factors. -/
theorem iSup_scale {c : ℝ} (hc : 0 ≤ c) :
    (⨆ t, xSlice Ω (c • f t)) = ENNReal.ofReal c * (⨆ t, xSlice Ω (f t)) ∧
    (⨆ t, eLpNorm (c • f t) 6 (volume.restrict (near Ω))) =
      ENNReal.ofReal c * (⨆ t, eLpNorm (f t) 6 (volume.restrict (near Ω))) ∧
    (⨆ t, zSlice Ω (c • g t)) = ENNReal.ofReal c * (⨆ t, zSlice Ω (g t)) := by
  simp only [xSlice_smul, zSlice_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc,
    ENNReal.mul_iSup, and_self]

end Time

def unitBox : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

def boxIndicator : Plane → ℝ := unitBox.indicator (fun _ => 1)

theorem measurableSet_unitBox : MeasurableSet unitBox :=
  measurableSet_Icc.prod measurableSet_Icc

theorem measurable_boxIndicator : Measurable boxIndicator :=
  measurable_const.indicator measurableSet_unitBox

theorem boxIndicator_nonneg (y : Plane) : 0 ≤ boxIndicator y := by
  by_cases hy : y ∈ unitBox <;> simp [boxIndicator, hy]

theorem hasCompactSupport_boxIndicator : HasCompactSupport boxIndicator :=
  hasCompactSupport_indicator (isCompact_Icc.prod isCompact_Icc).closure

theorem boxIndicator_at_origin : boxIndicator (0, 0) = 1 := by
  simp [boxIndicator, unitBox]

theorem unitBox_subset_near : unitBox ⊆ near univ := by
  rintro y ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
  refine ⟨mem_univ _, (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 ?_⟩
  nlinarith [pow_le_pow_left₀ hx hx' 2, pow_le_pow_left₀ hy hy' 2]

theorem volume_unitBox : volume unitBox = 1 := by
  rw [unitBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

private theorem box_near {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    eLpNorm boxIndicator p (volume.restrict (near univ)) = 1 := by
  rw [boxIndicator, eLpNorm_indicator_const measurableSet_unitBox.nullMeasurableSet hp hp',
    Measure.restrict_apply measurableSet_unitBox, inter_eq_left.mpr unitBox_subset_near,
    volume_unitBox]
  simp

/-- The whole box is in the near region, so every weighted far term vanishes. -/
private theorem box_far (w : Plane → ℝ) :
    eLpNorm (fun y => w y * boxIndicator y) ⊤ (volume.restrict far) = 0 := by
  refine (eLpNorm_congr_ae (g := 0) ?_).trans eLpNorm_zero
  have hm : MeasurableSet far := measurableSet_le measurable_const (by unfold radius; fun_prop)
  filter_upwards [ae_restrict_mem hm] with y hy
  change 2 ≤ radius y at hy
  have hn : y ∉ unitBox := fun h => (not_lt.mpr hy) (unitBox_subset_near h).2
  simp [boxIndicator, hn]

theorem xSlice_boxIndicator : xSlice univ boxIndicator = 1 := by
  rw [xSlice, box_far wake, add_zero, box_near (by norm_num) (by simp)]

theorem xSlice_boxIndicator_pos_finite :
    0 < xSlice univ boxIndicator ∧ xSlice univ boxIndicator < ⊤ := by
  simp [xSlice_boxIndicator]

/-- Constant one in the product estimate is attained on the unit square. -/
theorem zSlice_mul_boxIndicator :
    zSlice univ (boxIndicator * boxIndicator) =
      xSlice univ boxIndicator * xSlice univ boxIndicator := by
  have h : boxIndicator * boxIndicator = boxIndicator := by
    funext y
    by_cases hy : y ∈ unitBox <;> simp [boxIndicator, hy]
  rw [h, zSlice, box_far (fun y => wake y ^ 2), add_zero, box_near (by norm_num) (by simp),
    xSlice_boxIndicator, one_mul]

end WakeProduct
end Finn
