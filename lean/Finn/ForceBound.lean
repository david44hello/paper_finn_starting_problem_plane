-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Weak
public import Finn.WindowVolterra
public import Finn.WindowDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ForceBound

private theorem decay_three (τ : ℝ) :
    decay τ 3 (ENNReal.ofReal 3) (1/2) = τ ^ (-(1/2:ℝ)) := by
  unfold decay
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3)]
  rw [show (1/2 + 1/3 - (3:ℝ)⁻¹) = 1/2 by ring]

private theorem measurable_speed {P : Trajectory} (hp : P.Admissible) :
    MeasurableSpeed P.h := by
  refine ⟨?_, Weak.drive_bounds hp⟩
  apply Monotone.measurable
  intro x y hxy
  rcases hp.2 with h | ⟨b, hb, _⟩
  · exact ((h x).trans (h y).symm).le
  · have h := hb.2.1 (show x - b ≤ y - b by linarith)
    simpa only [sub_add_cancel] using h

private theorem pairing_bound {Ω : Set Plane} {u g : Field}
    (hg : MemLp g (ENNReal.ofReal (3/2)) volume)
    {D : ℝ≥0∞} (hD : D < ⊤)
    (hu : eLpNorm u (ENNReal.ofReal 3) (dx Ω) ≤ D) :
    ‖pairing Ω u g‖ₑ ≤ eLpNorm g (ENNReal.ofReal (3/2)) volume * D := by
  have hconj : Real.HolderConjugate (3/2) 3 := by
    constructor <;> norm_num
  have hμ : dx Ω ≤ (volume : Measure Plane) := Measure.restrict_le_self
  have hgΩ : MemLp g (ENNReal.ofReal (3/2)) (dx Ω) :=
    hg.mono_measure hμ
  have hmono : eLpNorm g (ENNReal.ofReal (3/2)) (dx Ω) ≤
      eLpNorm g (ENNReal.ofReal (3/2)) volume := by
    apply eLpNorm_mono_measure
    exact hμ
  have hcomm : pairing Ω u g = pairing Ω g u := by
    unfold pairing
    apply integral_congr_ae
    exact Eventually.of_forall fun y => real_inner_comm _ _
  rw [hcomm]
  refine (Window.pairing_le hconj hgΩ (hu.trans_lt hD)).trans ?_
  exact mul_le_mul hmono hu (by positivity) (by positivity)

private def kernelMass (k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (k ^ (1/2:ℝ) / (1/2))

open MeasureTheory.Measure in
private theorem reflected_kernel (t : ℝ) {k : ℝ} (hk : 0 < k) :
    (∫⁻ r in Ioo (t-k) t, ENNReal.ofReal ((t-r) ^ (-(1/2:ℝ)))) =
      kernelMass k := by
  have hn : MeasurePreserving (fun r : ℝ => -r) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    apply map_neg_eq_self
  have ha : MeasurePreserving (fun r : ℝ => t + r) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    apply map_add_left_eq_self
  have hp : MeasurePreserving (fun r : ℝ => t - r) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using ha.comp hn
  have hpre : (fun r : ℝ => t - r) ⁻¹' Ioo 0 k = Ioo (t-k) t := by
    ext r
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hmap : Measure.map (fun r : ℝ => t - r)
      (volume.restrict (Ioo (t-k) t)) = volume.restrict (Ioo 0 k) := by
    ext s hs
    rw [Measure.map_apply hp.measurable hs,
      Measure.restrict_apply (hp.measurable hs), Measure.restrict_apply hs,
      ← hpre, ← preimage_inter,
      ← Measure.map_apply hp.measurable (hs.inter measurableSet_Ioo), hp.map_eq]
  have hf : Measurable (fun u : ℝ => ENNReal.ofReal (u ^ (-(1/2:ℝ)))) := by
    fun_prop
  have h := lintegral_map (μ := volume.restrict (Ioo (t-k) t)) hf hp.measurable
  rw [hmap] at h
  have hi := Window.lintegral_power hk (e := -(1/2:ℝ)) (by norm_num)
  rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num] at hi
  exact h.symm.trans hi

private theorem time_bound {t k Z : ℝ} {A : ℝ≥0∞} {f : ℝ → ℝ}
    (hk : 0 < k) (hA : A < ⊤) (hZ : 0 ≤ Z)
    (hf : ∀ᵐ r ∂volume.restrict (Ioo (t-k) t),
      ‖f r‖ₑ ≤ A * ENNReal.ofReal Z * ENNReal.ofReal ((t-r) ^ (-(1/2:ℝ)))) :
    |∫ r in Ioo (t-k) t, f r| ≤ (A * kernelMass k).toReal * Z := by
  have hm : Measurable (fun r : ℝ =>
      ENNReal.ofReal ((t-r) ^ (-(1/2:ℝ)))) := by
    fun_prop
  have hb : ‖∫ r in Ioo (t-k) t, f r‖ₑ ≤
      A * kernelMass k * ENNReal.ofReal Z := by
    calc
      _ ≤ ∫⁻ r in Ioo (t-k) t, ‖f r‖ₑ := by
        apply eNorm_integral_le_lintegral_eNorm
      _ ≤ ∫⁻ r in Ioo (t-k) t,
          A * ENNReal.ofReal Z * ENNReal.ofReal ((t-r) ^ (-(1/2:ℝ))) :=
        lintegral_mono_ae hf
      _ = _ := by
        rw [lintegral_const_mul _ hm, reflected_kernel t hk]
        exact mul_right_comm _ _ _
  have hfin : A * kernelMass k * ENNReal.ofReal Z ≠ ⊤ := by
    unfold kernelMass
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hA.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono hfin hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hZ] at hr
  rw [← Real.norm_eq_abs]
  exact hr

theorem uniform_force {K : Set Plane} {T : Evolution} {g : Field} (hw : Window K T)
    (hg : Weak.test g) (k : ℝ) (hk : 1 ≤ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (P : Trajectory) (t : ℝ) (Z : ℝ), 0 ≤ Z →
      P.a ∈ Ioc (0:ℝ) (1/4) → P.Admissible →
      (∀ᵐ r ∂volume.restrict (Ioo (t-k) t), MemLp (P.F r) 3 (dx (exterior K P.a)) ∧
        tensorNorm (exterior K P.a) (P.F r) 3 ≤ ENNReal.ofReal Z) →
      |Weak.forceTerm K T P t g k| ≤ B * Z := by
  have hk' : 0 < k := by linarith
  have hthree : ENNReal.ofReal 3 = (3 : ℝ≥0∞) := by norm_num
  have hgm : MemLp g (ENNReal.ofReal (3/2)) volume := by
    apply hg.1.1.continuous.memLp_of_hasCompactSupport
    exact hg.1.2.1
  obtain ⟨C, hC, hwC⟩ :=
    hw k hk' 3 (by norm_num) (ENNReal.ofReal 3) le_rfl
  let A := eLpNorm g (ENNReal.ofReal (3/2)) volume * ENNReal.ofReal C
  have hA : A < ⊤ :=
    ENNReal.mul_lt_top hgm.eLpNorm_lt_top ENNReal.ofReal_lt_top
  refine ⟨(A * kernelMass k).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro P t Z hZ ha hp hF
  have hm := measurable_speed hp
  unfold Weak.forceTerm
  refine time_bound (t := t) hk' hA hZ ?_
  filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with r hrF hr
  have hlag : t-r ∈ Ioc 0 k := by
    rcases hr with ⟨hr₁, hr₂⟩
    constructor <;> linarith
  have hmem : MemLp (P.F r) (ENNReal.ofReal 3) (dx (exterior K P.a)) := by
    rw [hthree]
    exact hrF.1
  have hnorm : tensorNorm (exterior K P.a) (P.F r) (ENNReal.ofReal 3) ≤
      ENNReal.ofReal Z := by
    rw [hthree]
    exact hrF.2
  have hu : eLpNorm (T.divergence P.a P.h t r (P.F r))
      (ENNReal.ofReal 3) (dx (exterior K P.a)) ≤
      ENNReal.ofReal (C * (t-r) ^ (-(1/2:ℝ))) * ENNReal.ofReal Z := by
    refine ((hwC P.a ha P.h hm r t hlag).2 (by norm_num) (P.F r) hmem).trans ?_
    rw [decay_three]
    exact mul_le_mul_of_nonneg_left hnorm (by positivity)
  calc
    _ ≤ eLpNorm g (ENNReal.ofReal (3/2)) volume *
        (ENNReal.ofReal (C * (t-r) ^ (-(1/2:ℝ))) * ENNReal.ofReal Z) :=
      pairing_bound hgm (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top) hu
    _ = _ := by
      unfold A
      rw [ENNReal.ofReal_mul hC.le]
      ac_rfl

end Finn.ForceBound
