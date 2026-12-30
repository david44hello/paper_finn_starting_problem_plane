-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakTest
public import Finn.Window

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! One L⁴ estimate at positive lag controls all the pairings needed
for the moving-test argument. A power strictly above −1 suffices for
both absolute integrability and the initial trace. -/

variable {Ω : Set Plane} {s b t : ℝ} {U g : Flow} {I : Set ℝ}

structure Lag (Ω : Set Plane) (s b : ℝ) (U : Flow) where
  e : ℝ
  above : -1 < e
  C : ℝ≥0∞
  finite : C < ⊤
  bound : ∀ u ∈ Ioo s b,
    eLpNorm (U u) 4 (dx Ω) ≤ ENNReal.ofReal ((u-s) ^ e) * C

namespace Lag

theorem mem (w : Lag Ω s b U) {u : ℝ} (hu : u ∈ Ioo s b) : MemLp (U u) 4 (dx Ω) :=
  (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
    ((w.bound u hu).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top w.finite))

theorem pairing_bound (w : Lag Ω s b U) (ht : t ∈ Ioo s b)
    {v : Field} (hv : MemLp v (4/3) (dx Ω)) :
    ‖pairing Ω (U t) v‖ₑ ≤
      ENNReal.ofReal ((t-s) ^ w.e) * w.C * eLpNorm v (4/3) (dx Ω) := by
  have hq : ENNReal.ofReal (4/3 : ℝ) = 4/3 := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have hc : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
  have h := Window.pairing_le (Ω := Ω) (f := U t) (g := v) hc
    (by rw [ENNReal.ofReal_ofNat]; exact w.mem ht) (by rw [hq]; exact hv.eLpNorm_lt_top)
  rw [ENNReal.ofReal_ofNat,hq] at h
  exact h.trans (mul_le_mul_left (w.bound t ht) _)

private theorem power_limit {l : Filter ℝ} {e : ℝ} (he : -1 < e)
    (hl : l ≤ 𝓝 t) (hi : ∀ᶠ u in l, u ∈ Ioo s b) :
    Tendsto (fun u => (u-s) ^ e * ‖u-t‖) l (𝓝 0) := by
  have hh : Tendsto (fun u => u - s) l (𝓝 (t-s)) :=
    (tendsto_id.mono_left hl).sub_const s
  by_cases ht : t = s
  · subst t
    have ha : 0 < e+1 := by linarith
    have h := hh.rpow_const (Or.inr ha.le)
    rw [sub_self, Real.zero_rpow ha.ne'] at h
    refine h.congr' ?_
    filter_upwards [hi] with u hu
    have hu' := sub_pos.mpr hu.1
    rw [Real.norm_of_nonneg hu'.le, Real.rpow_add_one hu'.ne']
  · have h := hh.rpow_const (Or.inl (sub_ne_zero.mpr ht) : t-s ≠ 0 ∨ 0 ≤ e)
    have h' := h.mul ((tendsto_id.mono_left hl).sub_const t).norm
    simpa using h'

/-- The test increment supplies an extra factor |u−t|. At t = s it
absorbs the singularity in the estimate for a divergence datum. -/
theorem vanishing (w : Lag Ω s b U) {l : Filter ℝ} (hl : l ≤ 𝓝 t)
    (hi : ∀ᶠ u in l, u ∈ Ioo s b) (hn : ∀ᶠ u in l, u ≠ t)
    (hg : ∀ u, MemLp (g u) (4/3) (dx Ω))
    (hb : ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ u, u ≠ t →
      eLpNorm (g u) (4/3) (dx Ω) ≤ ‖u-t‖ₑ * B) :
    Tendsto (fun u => pairing Ω (U u) (g u)) l (𝓝 0) := by
  obtain ⟨B,hB,hg'⟩ := hb
  have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (power_limit w.above hl hi))
    (Or.inr (ENNReal.mul_lt_top w.finite hB).ne)
  rw [ENNReal.ofReal_zero, zero_mul] at h
  apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hi,hn] with u hu hne
  refine (w.pairing_bound hu (hg u)).trans ((mul_le_mul_right (hg' u hne) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hu.1.le) _), ofReal_norm]
  ac_rfl

theorem integrable (w : Lag Ω s b U) (hsb : s < b) (hg : Probe Ω I g)
    (hc : ContinuousOn (fun t => pairing Ω (U t) (g t)) (Ioo s b)) :
    IntegrableOn (fun t => pairing Ω (U t) (g t)) (Ioo s b) := by
  obtain ⟨B,hB,hb⟩ := hg.uniform (4/3)
  refine ⟨hc.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  have he := (measurePreserving_sub_right volume s).setLIntegral_comp_preimage
    (measurableSet_Ioo (a := 0) (b := b-s)) (f := fun u => ENNReal.ofReal (u ^ w.e))
    (by fun_prop)
  have hi : (fun u => u-s) ⁻¹' Ioo 0 (b-s) = Ioo s b := by
    ext u
    simp only [mem_preimage, mem_Ioo, sub_pos, sub_lt_sub_iff_right]
  rw [hi,Window.lintegral_power (sub_pos.mpr hsb) w.above] at he
  rw [HasFiniteIntegral]
  refine (setLIntegral_mono' measurableSet_Ioo
    (g := fun u => ENNReal.ofReal ((u-s)^w.e) * (w.C * B)) ?_).trans_lt ?_
  · intro u hu
    rw [← mul_assoc]
    exact (w.pairing_bound hu (hg.mem _ u)).trans (mul_le_mul_right (hb u) _)
  · rw [lintegral_mul_const' _ _ (ENNReal.mul_lt_top w.finite hB).ne, he]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top w.finite hB)

end Lag
end Finn.MildWeak
