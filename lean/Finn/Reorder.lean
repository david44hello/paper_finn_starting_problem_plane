-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.KernelSpace
public import Finn.ShiftDrift

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn.KernelSpace

theorem measurable_reorder (F : ℝ → Plane → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    Measurable (reorder F) :=
  hF.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-- Split the plane and move the longitudinal integral outside the time integral.
The time measure may be restricted to positive delays. -/
private theorem lintegral_plane_swap (μ : Measure ℝ) [SFinite μ]
    (G : ℝ → Plane → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    (∫⁻ s, (∫⁻ p : Plane, G s p) ∂μ) =
      ∫⁻ z : ℝ, ∫⁻ s, (∫⁻ w : ℝ, G s (z,w)) ∂μ := by
  calc
    _ = ∫⁻ s, (∫⁻ z : ℝ, ∫⁻ w : ℝ, G s (z,w)) ∂μ := by
      refine lintegral_congr fun s => ?_
      exact lintegral_prod (μ := volume) (ν := volume) (G s) hG.of_uncurry_left.aemeasurable
    _ = _ := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      apply Measurable.lintegral_prod_right
      exact hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

/-- The coordinate permutation preserves squared mass, including infinite mass. -/
theorem reorder_mass (F : ℝ → Plane → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    mass (reorder F) = ∫⁻ t, ∫⁻ y : Plane, F t y ^ 2 :=
  (lintegral_plane_swap volume (fun t y => F t y ^ 2) (hF.pow_const (2 : ℕ))).symm

/-- Write the causal convolution in the order used for the slice estimates of Lemma 8. -/
private theorem reorder_kernel (F : ℝ → Plane → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (t x y : ℝ) :
    (∫⁻ s in Iio t, ∫⁻ p : Plane,
      ENNReal.ofReal ((bracket ((x,y) - p) (t - s) ^ 3)⁻¹) * F s p) =
      ∫⁻ z : ℝ, ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ w : ℝ,
        ENNReal.ofReal ((bracket (x-z,y-w) τ ^ 3)⁻¹) * F (t - τ) (z,w) := by
  have hpre : (fun τ => t - τ) ⁻¹' Iio t = Ioi (0 : ℝ) := by
    ext τ
    simp only [mem_preimage, mem_Iio, mem_Ioi, sub_lt_self_iff]
  rw [← (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subLeft t) _ (Iio t), hpre]
  simp only [sub_sub_cancel]
  refine lintegral_plane_swap (volume.restrict (Ioi 0))
    (fun τ p => ENNReal.ofReal ((bracket ((x,y) - p) τ ^ 3)⁻¹) * F (t - τ) p) ?_
  apply Measurable.mul
  · unfold bracket radius
    fun_prop
  · exact hF.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)

/-- Variable drift in Lemma 8 costs a factor of eight in the scalar kernel bound. -/
theorem reduce {h : ℝ → ℝ} (hh : Start h) {C : ℝ} (hC : 0 ≤ C) (K : ℝ → Plane → ℝ)
    (hK : ∀ τ > 0, ∀ z, ‖K τ z‖ ≤ C * ((radius z + Real.sqrt τ) ^ 3)⁻¹)
    (F : ℝ → Plane → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) (t x y : ℝ) :
    ENNReal.ofReal ((wake (x,y))⁻¹) * (∫⁻ s in Iio t, ∫⁻ z : Plane,
      ‖K (t - s) ((x,y) - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
        ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0))‖ₑ * F s z) ≤
      ENNReal.ofReal (8 * C) * majorant (reorder F) (x,t,y) := by
  refine (mul_le_mul_right
    (ShiftDrift.lintegral_kernel_le_extendOne hh hC hK F t (x,y)) _).trans_eq ?_
  rw [mul_left_comm, reorder_kernel F hF t x y]
  rfl

end Finn.KernelSpace
