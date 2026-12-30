-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationGamma
public import Finn.RepresentationAnnular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open Vorticity

/-! The three regions of the single order-three stress convolution.
The far spatial exception can depend on the delay. It is discarded before
Tonelli is used on the explicit scalar kernel. -/

variable {y : Plane} {Z : ℝ≥0∞} {f : Scalar} {τ : ℝ}

def close (y : Plane) := {z | radius (y-z) < 1/2}

private theorem disk_meas : MeasurableSet (disk 2) := by
  unfold disk radius
  exact measurableSet_lt (by fun_prop) measurable_const

private theorem close_meas (y : Plane) : MeasurableSet (close y) := by
  unfold close radius
  exact measurableSet_lt (by fun_prop) measurable_const

private theorem area_le {Ω : Set Plane} (ho : Ω ⊆ disk 2) :
    volume Ω ≤ volume (Geometry.closedDisk 2) :=
  measure_mono fun _ hz => (show radius _ < 2 from ho hz).le

private theorem mass_le {Ω : Set Plane} (ho : Ω ⊆ disk 2)
    (hm : AEStronglyMeasurable f (dx Ω)) (hf : eLpNorm f 3 (dx (disk 2)) ≤ Z) :
    (∫⁻ z, ‖f z‖ₑ ∂dx Ω) ≤ areaFactor * Z := by
  rw [mul_comm]
  refine lintegral_eNorm_le_eLpNorm_one.trans
    ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 3) hm).trans ?_)
  rw [dx, Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    show (1 : ℝ)/1 - 1/3 = 2/3 by norm_num]
  exact mul_le_mul ((eLpNorm_mono_measure _ (Measure.restrict_mono_set volume ho)).trans hf)
    (ENNReal.rpow_le_rpow (area_le ho) (by norm_num : (0:ℝ) ≤ 2/3)) (by positivity)
    (by positivity)

def localProfile (y : Plane) (τ : ℝ) := if radius y ≤ 5/2 then gamma τ else 0

theorem measurable_localProfile (y : Plane) : Measurable (localProfile y) := by
  unfold localProfile
  by_cases hy : radius y ≤ 5/2
  · simpa [hy] using measurable_gamma
  simp [hy]

theorem integral_localProfile (y : Plane) :
    (∫⁻ τ in Ioi (0:ℝ), localProfile y τ) = Far.localKernel y := by
  by_cases hy : radius y ≤ 5/2 <;>
    simp [localProfile, hy, Far.localKernel, Far.localMass, gamma]

/-- Geometry of the near diagonal and the L³ pairing on that precise set. -/
theorem close_le (ht : 0 < τ) (y : Plane) (hf : eLpNorm f 3 (dx (disk 2)) ≤ Z) :
    slice 3 τ y f (disk 2 ∩ close y) ≤ (8 + areaFactor) * Z * localProfile y τ := by
  by_cases hy : radius y ≤ 5/2
  · simp only [localProfile, hy, ↓reduceIte]
    rw [mul_right_comm]
    exact (pair_gamma ht τ y (area_le inter_subset_left) f).trans
      (mul_le_mul_right ((eLpNorm_mono_measure _
        (Measure.restrict_mono_set volume inter_subset_left)).trans hf) _)
  have he : disk 2 ∩ close y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    have h1 : radius z < 2 := hz.1
    have h2 : radius (y-z) < 1/2 := hz.2
    exact hy (by linarith [triangle y z])
  simp [he, slice, dx]

theorem disk_le (ht : 0 < τ) (y : Plane) (hZ : Z < ⊤)
    (hf : eLpNorm f 3 (dx (disk 2)) ≤ Z) :
    slice 3 τ y f (disk 2) ≤ areaFactor * Z * sepKernel 1 y τ +
      (8 + areaFactor) * Z * localProfile y τ := by
  have hs : slice 3 τ y f (disk 2 ∩ (close y)ᶜ) ≤ areaFactor * Z * sepKernel 1 y τ := by
    have ho : disk 2 ∩ (close y)ᶜ ⊆ disk 2 := inter_subset_left
    have hm := (aestronglyMeasurable_of_eLpNorm_lt_top (hf.trans_lt hZ)).mono_measure
      (Measure.restrict_mono_set volume ho)
    refine slice_sep 1 τ hm ?_ (mass_le ho hm hf)
    filter_upwards [ae_restrict_mem (disk_meas.inter (close_meas y).compl)] with z hz
    exact fun _ => ⟨(show radius z < 2 from hz.1).le, le_of_not_gt hz.2⟩
  have hsplit : slice 3 τ y f (disk 2) =
      slice 3 τ y f (disk 2 ∩ (close y)ᶜ) + slice 3 τ y f (disk 2 ∩ close y) := by
    unfold slice dx
    rw [← lintegral_add_compl _ (close_meas y), Measure.restrict_restrict (close_meas y),
      Measure.restrict_restrict (close_meas y).compl, inter_comm (close y),
      inter_comm (close y)ᶜ, add_comm]
  rw [hsplit]
  exact add_le_add hs (close_le ht y hf)

def outerProfile (y : Plane) (τ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in far, ENNReal.ofReal ((bracket (y-z) τ ^ 3)⁻¹) * ENNReal.ofReal ((wake z ^ 2)⁻¹)

theorem integral_outerProfile (y : Plane) :
    (∫⁻ τ in Ioi (0:ℝ), outerProfile y τ) = Far.outerKernel y := by
  unfold outerProfile Far.outerKernel
  have hm : Measurable (Function.uncurry fun (τ : ℝ) (z : Plane) =>
      ENNReal.ofReal ((bracket (y-z) τ ^ 3)⁻¹) * ENNReal.ofReal ((wake z ^ 2)⁻¹)) := by
    unfold Function.uncurry bracket radius wake
    fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun z => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

theorem outer_le (y : Plane) (τ : ℝ)
    (hf : ∀ᵐ z ∂dx far, ‖f z‖ₑ ≤ Z * ENNReal.ofReal ((wake z ^ 2)⁻¹)) :
    slice 3 τ y f far ≤ Z * outerProfile y τ := by
  have hm : Measurable fun z => ENNReal.ofReal ((bracket (y-z) τ ^ 3)⁻¹) *
      ENNReal.ofReal ((wake z ^ 2)⁻¹) := by
    unfold bracket radius wake
    fun_prop
  rw [outerProfile, ← lintegral_const_mul _ hm]
  apply lintegral_mono_ae
  filter_upwards [hf] with z hz
  rw [mul_left_comm Z]
  exact mul_le_mul_right hz _

theorem split_le (ht : 0 < τ) (y : Plane) (hZ : Z < ⊤)
    (hn : eLpNorm f 3 (dx (disk 2)) ≤ Z)
    (hf : ∀ᵐ z ∂dx far, ‖f z‖ₑ ≤ Z * ENNReal.ofReal ((wake z ^ 2)⁻¹)) :
    slice 3 τ y f univ ≤ (areaFactor * Z * sepKernel 1 y τ +
      (8 + areaFactor) * Z * localProfile y τ) + Z * outerProfile y τ := by
  refine le_trans (le_of_eq ?_) (add_le_add (disk_le ht y hZ hn) (outer_le y τ hf))
  have he : (disk 2)ᶜ = far := by ext z; simp [disk, far]
  unfold slice dx
  rw [Measure.restrict_univ, ← lintegral_add_compl _ disk_meas, he]

/-- The stress history with its two spatial norms kept distinct from
the annular coefficient bounds. The separated term still carries Z. -/
theorem force_history {h : Speed} {t : ℝ} {F : Stress} (Ω : Set Plane) (y : Plane)
    (hm : Moving h t (stressSize F)) (hZ : Z < ⊤)
    (hn : ∀ s ≤ t, tensorNorm (disk 2) (F s) 3 ≤ Z)
    (hf : ∀ s ≤ t, ∀ᵐ z ∂dx far, ENNReal.ofReal (matrixSize (F s z)) ≤
      Z * ENNReal.ofReal ((wake z ^ 2)⁻¹)) :
    history h t 3 Ω (stressSize F) y ≤
      8 * (areaFactor * Z * Far.annularKernel 1 y +
        (8 + areaFactor) * Z * Far.localKernel y + Z * Far.outerKernel y) := by
  let g := fun τ => (areaFactor * Z * sepKernel 1 y τ +
    (8 + areaFactor) * Z * localProfile y τ) + Z * outerProfile y τ
  have hs : ∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)),
      slice 3 τ y (stressSize F (t-τ)) univ ≤ g τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hl := sub_le_self t (mem_Ioi.mp hτ).le
    refine split_le (mem_Ioi.mp hτ) y hZ (hn _ hl) ?_
    filter_upwards [hf _ hl] with z hz
    rw [stressSize, Real.eNorm_of_nonneg (show 0 ≤ matrixSize _ from Real.sqrt_nonneg _)]
    exact hz
  refine (history_le hm 3 Ω y hs).trans_eq ?_
  have h₁ : Measurable fun τ => areaFactor * Z * sepKernel 1 y τ :=
    measurable_const.mul (measurable_sep 1 y)
  have h₂ : Measurable fun τ => (8 + areaFactor) * Z * localProfile y τ :=
    measurable_const.mul (measurable_localProfile y)
  have ha : Measurable fun τ => areaFactor * Z * sepKernel 1 y τ +
      (8 + areaFactor) * Z * localProfile y τ := h₁.add h₂
  unfold g
  rw [lintegral_add_left ha, lintegral_add_left h₁,
    lintegral_const_mul _ (measurable_sep 1 y), lintegral_const_mul _ (measurable_localProfile y),
    lintegral_const_mul' _ _ hZ.ne, integral_localProfile, integral_outerProfile,
    show ENNReal.ofReal (2 ^ 3) = 8 by norm_num]
  rfl

end Finn.Representation
