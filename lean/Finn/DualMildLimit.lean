-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! A uniform L¹ bound in the terminal test extends both the absolute
integrability and the signed identity. Fatou applied to differences
controls the passage to the limit even for a merely a.e. defined source. -/

variable {Ω : Set Plane} {μ : Measure ℝ} {Y : Flow} {f g x y : Field} {C : ℝ≥0∞}

private theorem limit_bound {a : ℕ → ℝ → ℝ} {b : ℝ → ℝ} {d : ℕ → ℝ≥0∞}
    (ha : ∀ n, Integrable (a n) μ) (hb : AEStronglyMeasurable b μ)
    (hl : ∀ᵐ u ∂μ, Tendsto (fun n => a n u) atTop (𝓝 (b u)))
    (hd : Tendsto d atTop (𝓝 C)) (he : ∀ n, eLpNorm (a n) 1 μ ≤ d n) :
    eLpNorm b 1 μ ≤ C :=
  (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (ha n).aestronglyMeasurable)
    b hb hl).trans ((liminf_le_liminf (Eventually.of_forall he)).trans_eq hd.liminf_eq)

private theorem test_sub (hY : ∀ᵐ u ∂μ, Datum Ω (Y u)) (hf : Probe Ω f) (hg : Probe Ω g) :
    integralTest Ω Y f - integralTest Ω Y g =ᵐ[μ] integralTest Ω Y (f-g) := by
  filter_upwards [hY] with u hu
  simp only [integralTest, pairing, Pi.sub_apply, inner_sub_right]
  rw [integral_sub (inner_integrable hu.1 (smooth_mem hf.1))
    (inner_integrable hu.1 (smooth_mem hg.1))]

/-- Extension of a time-integrated scalar identity by solenoidal density.
The L¹ norm estimate is retained for every L² test, with the same constant. -/
theorem extend (hd : Density Ω) (hC : C < ⊤) (hx : Datum Ω x) (hy : Datum Ω y)
    (hY : ∀ᵐ u ∂μ, Datum Ω (Y u))
    (ht : ∀ q, Probe Ω q → Integrable (integralTest Ω Y q) μ ∧
      (∫⁻ u, ‖integralTest Ω Y q u‖ₑ ∂μ) ≤ C * eLpNorm q 2 (dx Ω) ∧
      pairing Ω x q = pairing Ω y q + ∫ u, integralTest Ω Y q u ∂μ)
    (hg : MemLp g 2 (dx Ω)) :
    Integrable (integralTest Ω Y g) μ ∧
    (∫⁻ u, ‖integralTest Ω Y g u‖ₑ ∂μ) ≤ C * eLpNorm g 2 (dx Ω) ∧
    pairing Ω x g = pairing Ω y g + ∫ u, integralTest Ω Y g u ∂μ := by
  obtain ⟨w,q,hw,hq,hlim,hpair⟩ := approximate hd hg
  let a := fun n => integralTest Ω Y (q n)
  let b := integralTest Ω Y g
  let d := fun n => eLpNorm (q n - w) 2 (dx Ω)
  have ha (n) : Integrable (a n) μ := (ht _ (hq n)).1
  have hl : ∀ᵐ u ∂μ, Tendsto (fun n => a n u) atTop (𝓝 (b u)) :=
    hY.mono fun _ hu => hpair _ hu
  have hb : AEStronglyMeasurable b μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (ha n).aestronglyMeasurable) hl
  have hn {r} (hr : Probe Ω r) :
      eLpNorm (integralTest Ω Y r) 1 μ ≤ C * eLpNorm r 2 (dx Ω) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (ht _ hr).1.aestronglyMeasurable]
    exact (ht _ hr).2.1
  have hbound (M : ℝ≥0∞) : Tendsto (fun n => C * (M + d n)) atTop (𝓝 (C * M)) := by
    simpa only [add_zero] using
      ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x := M)).add hlim) (Or.inr hC.ne)
  have hnorm : eLpNorm b 1 μ ≤ C * eLpNorm g 2 (dx Ω) := by
    refine limit_bound ha hb hl (hbound _) fun n => (hn (hq n)).trans ?_
    refine mul_le_mul_right ?_ C
    have h := eLpNorm_add_le (μ := dx Ω) (f := w) (g := q n - w) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add hw le_rfl)
  have hdiff (n) : eLpNorm (a n - b) 1 μ ≤ C * d n := by
    refine limit_bound (fun m => (ha n).sub (ha m)) ((ha n).aestronglyMeasurable.sub hb)
      (hl.mono fun _ hu => tendsto_const_nhds.sub hu) (hbound (d n)) fun m => ?_
    rw [eLpNorm_congr_ae (test_sub hY (hq n) (hq m))]
    refine (hn ((hq n).sub (hq m))).trans (mul_le_mul_right ?_ C)
    simpa only [sub_sub_sub_cancel_right] using eLpNorm_sub_le (μ := dx Ω)
      (f := q n - w) (g := q m - w) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hl1 : Tendsto (fun n => eLpNorm (a n - b) 1 μ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => C * d n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr hC.ne)
    exact tendsto_const_nhds.squeeze h0 (fun _ => bot_le) hdiff
  have hi := tendsto_integral_of_L1' b (Eventually.of_forall ha) hl1
  have hmem := (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr
    (hnorm.trans_lt (ENNReal.mul_lt_top hC hg.eLpNorm_lt_top))
  refine ⟨memLp_one_iff_integrable.mp hmem, ?_, ?_⟩
  · rw [← eLpNorm_one_eq_lintegral_eNorm hb]
    exact hnorm
  · exact tendsto_nhds_unique (hpair _ hx)
      (((hpair _ hy).add hi).congr fun n => (ht _ (hq n)).2.2.symm)

end Finn.DualMild
