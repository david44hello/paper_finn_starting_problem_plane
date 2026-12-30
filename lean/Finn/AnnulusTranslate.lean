-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusMoving

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Annulus

open Metric
open scoped ContDiff

/-! Quantitative translation continuity, derived from weak derivatives
by moving a smooth test along a straight segment inside the open set. -/

variable {V Ω : Set Plane} {g v : Field} {z : Plane} {M : ℝ≥0∞} {δ : ℝ}

theorem slide_smooth (hg : SmoothTest V g) (z : Plane) (a : ℝ) :
    SmoothTest ((fun x : Plane => x + a • z) ⁻¹' V) (slide z g a) := by
  have hc : Continuous (fun x : Plane => x + a • z) := by fun_prop
  have hs : tsupport (slide z g a) ⊆ (fun x : Plane => x + a • z) ⁻¹' tsupport g :=
    closure_minimal (fun _ h => subset_tsupport g h) ((isClosed_tsupport g).preimage hc)
  exact ⟨hg.1.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Plane => x + a • z)),
    ((Homeomorph.addRight (a • z)).isCompact_preimage.mpr hg.2.1).of_isClosed_subset
      (isClosed_tsupport _) hs, hs.trans (preimage_mono hg.2.2)⟩

theorem slide_mem (hg : SmoothTest V g) (z : Plane) (a : ℝ) :
    MemLp (slide z g a) (4/3) volume ∧
    eLpNorm (slide z g a) (4/3) volume = eLpNorm g (4/3) volume := by
  have hm : MemLp g (4/3) volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  have hp := measurePreserving_add_right (volume : Measure Plane) (a • z)
  exact ⟨hm.comp_measurePreserving hp, eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hp⟩

theorem slide_deriv (hg : SmoothTest V g) (hv : MemLp v 4 volume) (z : Plane) (a : ℝ) :
    HasDerivAt (fun b => pairing univ v (slide z g b))
      (pairing univ v (direction z (slide z g a))) a := by
  have hl := ENNReal.Tendsto.const_mul (residual_limit z hg (hasDerivAt_id' a))
    (Or.inr hv.eLpNorm_lt_top.ne)
  rw [mul_zero] at hl
  have hd (b : ℝ) := (slide_mem hg z b).1
  have hD := (slide_mem (smooth_direction z hg) z a).1
  have h₀ : Tendsto (fun b => pairing univ v (residual z g (fun x => x) 1 a b))
      (𝓝[≠] a) (𝓝 0) := by
    apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) (fun b => ?_)
    exact pairing_four hv ((((hd b).sub (hd a)).const_smul _).sub (hD.const_smul _))
  have he : direction z (slide z g a) = slide z (direction z g) a := by
    funext x
    unfold slide direction
    rw [fderiv_comp_add_right]
  rw [he, hasDerivAt_iff_tendsto_slope]
  have h := h₀.add_const (pairing univ v (slide z (direction z g) a))
  rw [zero_add] at h
  refine h.congr fun b => ?_
  simp only [residual, one_smul, pair_sub hv (((hd b).sub (hd a)).const_smul _) hD,
    pair_smul, pair_sub hv (hd b) (hd a), sub_add_cancel, slope_def_module, smul_eq_mul]

theorem local_pair (ho : IsOpen Ω) (hg : SmoothTest Ω g) (v : Field) :
    pairing univ v g = pairing Ω v g := by
  rw [Tested.pairing_eq_dot ho.measurableSet hg.2.2]
  simp [Weak.dot,pairing,dx]

private theorem weak_bound (ho : IsOpen Ω) (hw : W14 Ω M v)
    (hg : SmoothTest Ω g) (i : Fin 2) :
    ‖pairing univ v (Dx i g)‖ₑ ≤ M * eLpNorm g (4/3) volume := by
  obtain ⟨G,hG,hG',he⟩ := hw.2.2 i
  rw [local_pair ho (Tested.smooth_Dx hg i), he g hg, eNorm_neg]
  have hm : MemLp g (4/3) volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  have hp : ENNReal.ofReal (4/3 : ℝ) = 4/3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hc : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
  have h := Window.pairing_le (Ω := Ω) (f := G) (g := g) hc
    (by rw [ENNReal.ofReal_ofNat]; exact hG) (by rw [hp]; exact (hm.restrict _).eLpNorm_lt_top)
  rw [ENNReal.ofReal_ofNat,hp] at h
  exact h.trans (mul_le_mul' hG' (eLpNorm_mono_measure _ Measure.restrict_le_self))

theorem direction_bound (ho : IsOpen Ω) (hv : MemLp v 4 volume) (hw : W14 Ω M v)
    (hg : SmoothTest Ω g) (z : Plane) :
    ‖pairing univ v (direction z g)‖ₑ ≤ 2 * M * ‖z‖ₑ * eLpNorm g (4/3) volume := by
  have he : direction z g = z.1 • Dx 0 g - (-z.2) • Dx 1 g := by
    have hz : z = z.1 • axis 0 - (-z.2) • axis 1 := by ext <;> simp [axis]
    funext x
    change fderiv ℝ g x z = z.1 • fderiv ℝ g x (axis 0) - (-z.2) • fderiv ℝ g x (axis 1)
    conv_lhs => rw [hz, map_sub, map_smul, map_smul]
  have hd (i : Fin 2) : MemLp (Dx i g) (4/3) volume :=
    (Tested.smooth_Dx hg i).1.continuous.memLp_of_hasCompactSupport (Tested.smooth_Dx hg i).2.1
  rw [he, pair_sub hv ((hd 0).const_smul _) ((hd 1).const_smul _), pair_smul, pair_smul]
  have h₁ : ‖z.1‖ₑ ≤ ‖z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have h₂ : ‖-z.2‖ₑ ≤ ‖z‖ₑ := by
    rw [eNorm_neg, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine eNorm_sub_le.trans ?_
  rw [eNorm_mul, eNorm_mul]
  exact (add_le_add (mul_le_mul' h₁ (weak_bound ho hw hg 0))
    (mul_le_mul' h₂ (weak_bound ho hw hg 1))).trans_eq (by ring)

theorem translate_test (ho : IsOpen Ω) (hv : MemLp v 4 volume) (hw : W14 Ω M v)
    (hM : M < ⊤) (hg : SmoothTest V g) (hδ : cthickening δ V ⊆ Ω) (hz : ‖z‖ ≤ δ) :
    ‖pairing univ v (slide z g 1) - pairing univ v g‖ₑ ≤
      2 * M * ‖z‖ₑ * eLpNorm g (4/3) volume := by
  let C := 2 * M * ‖z‖ₑ * eLpNorm g (4/3) volume
  have hG : MemLp g (4/3) volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  have hfin := hG.eLpNorm_lt_top
  have hc : C < ⊤ := by unfold C; finiteness
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C.toReal)
    (fun a _ => (slide_deriv hg hv z a).hasDerivWithinAt)
  rw [show slide z g 0 = g from by ext; simp [slide]] at h
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hc.ne]
  apply h
  intro a ha
  have hs := slide_smooth hg z a
  have ht : SmoothTest Ω (slide z g a) := by
    refine ⟨hs.1, hs.2.1, fun x hx => hδ (mem_cthickening_of_dist_le x (x+a • z) δ V (hs.2.2 hx) ?_)⟩
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2.le).trans hz
  have hb := direction_bound ho hv hw ht z
  rw [(slide_mem hg z a).2, ← ofReal_norm] at hb
  exact (ENNReal.ofReal_le_iff_le_toReal hc.ne).mp hb

def diff (v : Field) (z : Plane) : Field := fun x => v (x+z) - v x

theorem diff_mem (hv : MemLp v 4 volume) (z : Plane) : MemLp (diff v z) 4 volume :=
  (hv.comp_measurePreserving (measurePreserving_add_right volume z)).sub hv

theorem translate_four (ho : IsOpen Ω) (hv : MemLp v 4 volume) (hw : W14 Ω M v)
    (hM : M < ⊤) (hV : IsOpen V) (hδ : cthickening δ V ⊆ Ω) (hz : ‖z‖ ≤ δ) :
    eLpNorm (diff v z) 4 (dx V) ≤ 2 * M * ‖z‖ₑ := by
  have hc : 2 * M * ‖z‖ₑ < ⊤ := by finiteness
  suffices eLpNorm (diff v z) (ENNReal.ofReal 4) (dx V) ≤ 2 * M * ‖z‖ₑ by
    rwa [ENNReal.ofReal_ofNat] at this
  apply Smoothing.norm_le_of_smooth hV ((diff_mem hv z).restrict _) le_rfl hc
  intro g hg
  have hp : ENNReal.ofReal (Real.conjExponent 4) = 4/3 := by
    have h : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
    rw [h.conjExponent_eq, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hn : eLpNorm g (4/3) (dx V) = eLpNorm g (4/3) volume := by
    rw [dx, ← eLpNorm_indicator_eq_eLpNorm_restrict hV.measurableSet.nullMeasurableSet,
      Set.indicator_eq_self.mpr ((subset_tsupport g).trans hg.2.2)]
  have he : pairing univ (diff v z) g = pairing univ v (slide (-z) g 1) - pairing univ v g := by
    have hgm : MemLp g (4/3) volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
    have ha := Compact.integrable_pairing
      (hv.comp_measurePreserving (measurePreserving_add_right volume z)) hgm
    simp only [Function.comp_apply] at ha
    simp only [pairing, dx, Measure.restrict_univ, diff, inner_sub_left]
    rw [integral_sub ha (Compact.integrable_pairing hv hgm),
      ← integral_add_right_eq_self (fun x => inner ℝ (v x) (slide (-z) g 1 x)) z]
    simp [slide]
  rw [hp, hn, ← local_pair hV hg, he]
  simpa only [eNorm_neg] using translate_test ho hv hw hM hg hδ
    (z := -z) (by rwa [norm_neg])

end Finn.Annulus
