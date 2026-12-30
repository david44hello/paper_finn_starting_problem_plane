-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationShift
public import Finn.AnnulusGeometry
public import Finn.TimeKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open FarSource Vorticity

/-! The mean-corrected, localized term and spatially separated histories. -/

variable {y z : Plane} {f : Scalar} {M : ℝ≥0∞}

theorem triangle (y z : Plane) : radius y ≤ radius (y-z) + radius z := by
  simpa only [sub_add_cancel] using Annulus.radius_triangle (y-z) z

theorem radial_bound (hy : 2 ≤ radius y) (hz : z ∈ annulus) :
    radius z / (radius y * radius (y-z)) ≤ 6 * (radius y ^ 2)⁻¹ := by
  have hz' : radius z < 3/2 := hz.2
  have ha : 0 < radius y := by linarith
  have hb : 0 < radius (y-z) := by linarith [triangle y z]
  field_simp
  nlinarith [triangle y z, mul_le_mul_of_nonneg_right hz'.le ha.le]

/-- The canceled kernel is order |y|⁻² uniformly down to |y| = 2. -/
theorem localized_le (hy : 2 ≤ radius y) (hf : Bound 3 f M) :
    localized f y ≤ 6 * (factor 1 3 * M) * ENNReal.ofReal ((radius y ^ 2)⁻¹) := by
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_right (hf.mass (by norm_num)) _)
  rw [← lintegral_const_mul'' _ hf.mem.aestronglyMeasurable.eNorm]
  apply lintegral_mono
  intro z
  by_cases hz : f z = 0
  · simp [hz]
  refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal (radial_bound hy
    (hf.support (subset_tsupport _ hz)))).trans_eq ?_) _
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

def separated (y : Plane) := {z : Plane | radius z ≤ 2 ∧ 1/2 ≤ radius (y-z)}

def sepKernel (j : ℕ) (y : Plane) (τ : ℝ) : ℝ≥0∞ :=
  ⨆ z ∈ separated y, ENNReal.ofReal ((bracket (y-z) τ ^ (2+j))⁻¹)

theorem measurable_sep (j : ℕ) (y : Plane) : Measurable (sepKernel j y) :=
  TimeKernel.measurable_iSup_bracket y (separated y) (2+j)

theorem annulus_separated (hy : 2 ≤ radius y) (hz : z ∈ annulus) : z ∈ separated y := by
  have hz' : radius z < 3/2 := hz.2
  exact ⟨by linarith, by linarith [triangle y z]⟩

/-- Common spatial estimate. Separation need only hold where the
coefficient is nonzero. -/
theorem slice_sep (j : ℕ) (τ : ℝ) {Ω : Set Plane}
    (hm : AEStronglyMeasurable f (dx Ω))
    (hs : ∀ᵐ z ∂dx Ω, f z ≠ 0 → z ∈ separated y)
    (hf : (∫⁻ z, ‖f z‖ₑ ∂dx Ω) ≤ M) :
    slice (2+j) τ y f Ω ≤ M * sepKernel j y τ := by
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_right hf _)
  rw [← lintegral_const_mul'' _ hm.eNorm]
  apply lintegral_mono_ae
  filter_upwards [hs] with z hz
  by_cases he : f z = 0
  · simp [he]
  exact mul_le_mul_left (le_biSup
    (fun w => ENNReal.ofReal ((bracket (y-w) τ ^ (2+j))⁻¹)) (hz he)) _

theorem annular_history {h : Speed} {t : ℝ} {b : ℝ → Scalar} (j : ℕ)
    (hy : 2 ≤ radius y) (hm : Moving h t b)
    (hb : ∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)), Bound 3 (b (t-τ)) M) :
    history h t (2+j) univ b y ≤
      ENNReal.ofReal (2 ^ (2+j)) * (factor 1 3 * M) * Far.annularKernel j y := by
  rw [mul_assoc]
  change _ ≤ _ * (_ * ∫⁻ τ in Ioi (0:ℝ), sepKernel j y τ)
  rw [← lintegral_const_mul _ (measurable_sep j y)]
  apply history_le hm
  filter_upwards [hb] with τ hf
  apply slice_sep
  · rw [dx, Measure.restrict_univ]
    exact hf.mem.aestronglyMeasurable
  · exact ae_of_all _ fun z hz =>
      annulus_separated hy (hf.support (subset_tsupport _ hz))
  rw [dx, Measure.restrict_univ]
  exact hf.mass (by norm_num)

end Finn.Representation
