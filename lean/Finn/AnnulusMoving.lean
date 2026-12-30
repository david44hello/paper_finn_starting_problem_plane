-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusSlope

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Annulus

open FreeLift Finn.Geometry

/-! Removing the drift by testing the original equation against
translations. Neither time continuity in L⁴ nor a bound on ∂ₜU is used. -/

variable {Ω V : Set Plane} {g : Field} {r s t : ℝ} {d : ℝ → ℝ} {c : ℝ}
  {U : Flow} {h : Speed} {M : ℝ≥0∞}

theorem pair_sub {v f g : Field} (hv : MemLp v 4 volume)
    (hf : MemLp f (4/3) volume) (hg : MemLp g (4/3) volume) :
    pairing univ v (f-g) = pairing univ v f - pairing univ v g := by
  have := Tested.conjugate
  simpa only [pairing, dx, Measure.restrict_univ, Weak.dot] using
    Tested.dot_sub_right (Tested.integrable_inner hv hf) (Tested.integrable_inner hv hg)

theorem pair_smul (v g : Field) (c : ℝ) :
    pairing univ v (c • g) = c * pairing univ v g := by
  simp only [pairing, Pi.smul_apply, real_inner_smul_right, integral_const_mul]

private theorem pair_slope (hg : SmoothTest V g) (d : ℝ → ℝ) (c : ℝ) {u : ℝ}
    (hu : MemLp (U u) 4 volume) :
    slope (fun z => pairing univ (U z) (shift g (d z))) r u =
      slope (fun z => pairing univ (U z) (shift g (d r))) r u +
      c * pairing univ (U u) (shift (Dx 0 g) (d r)) +
      pairing univ (U u) (remainder g d c r u) := by
  have hm := shift_mem (Tested.smooth_Dx hg 0) (d r)
  rw [remainder, pair_sub hu (((shift_mem hg (d u)).sub (shift_mem hg (d r))).const_smul _)
    (hm.const_smul _), pair_smul, pair_smul, pair_sub hu (shift_mem hg _) (shift_mem hg _),
    slope_def_module, slope_def_module, smul_eq_mul, smul_eq_mul]
  ring

private theorem error_limit {I : Set ℝ} (hg : SmoothTest V g)
    (hd : HasDerivAt d c r) (hM : M < ⊤)
    (hu : ∀ u ∈ I, MemLp (U u) 4 volume ∧ eLpNorm (U u) 4 volume ≤ M) :
    Tendsto (fun u => pairing univ (U u) (remainder g d c r u)) (𝓝[I \ {r}] r) (𝓝 0) := by
  have hl := ENNReal.Tendsto.const_mul (slope_limit hg hd) (Or.inr hM.ne)
  rw [mul_zero] at hl
  apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hl.mono_left (nhdsWithin_mono _ (fun _ hx => hx.2))) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with u x
  have hm : MemLp (remainder g d c r u) (4/3) volume :=
    (((shift_mem hg (d u)).sub (shift_mem hg (d r))).const_smul _).sub
      ((shift_mem (Tested.smooth_Dx hg 0) (d r)).const_smul _)
  exact (pairing_four (hu u x.1).1 hm).trans (mul_le_mul_left (hu u x.1).2 _)

/-- A weak chain rule. Apply the fixed-test law also to the first
derivative of the test to obtain continuity of the second pairing. -/
theorem translated_derivative {I : Set ℝ} (hu : LocalStokes Ω h s U)
    (hr : s < r) (hg : SmoothTest V g) (hdiv : ∀ y, divV g y = 0)
    (hs : SmoothTest Ω (shift g (d r))) (hd : HasDerivAt d c r) (hM : M < ⊤)
    (hb : ∀ u ∈ I, MemLp (U u) 4 volume ∧ eLpNorm (U u) 4 volume ≤ M) :
    HasDerivWithinAt (fun u => pairing univ (U u) (shift g (d u)))
      (pairing univ (U r) (shift (lap g) (d r)) +
        (h r + c) * pairing univ (U r) (shift (Dx 0 g) (d r))) I r := by
  have hdv := shift_div hdiv (d r)
  have h₁ := hu.momentum r hr _ hs hdv
  have h₂ := (hu.momentum r hr _ (Tested.smooth_Dx hs 0) (div_Dx hs hdv)).continuousAt
  rw [shift_lap, shift_Dx] at h₁
  rw [shift_Dx] at h₂
  have h₃ := h₁.hasDerivWithinAt (s := I)
  have hl := (((hasDerivWithinAt_iff_tendsto_slope.mp h₃).add
    ((h₂.tendsto.mono_left nhdsWithin_le_nhds).const_mul c)).add (error_limit hg hd hM hb))
  rw [add_zero, add_assoc, ← add_mul] at hl
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u x
  exact (pair_slope hg d c (hb u x.1).1).symm

/-- On any cylinder that stays inside the fluid after translation,
the curl solves the heat equation all the way up to the terminal time. -/
theorem heat_of_local {a : ℝ} (hu : LocalStokes Ω h s U) (hh : Continuous h)
    (hi : Ioc a t ⊆ Ioi s)
    (hav : ∀ r ∈ Ioc a t, ∀ y ∈ V, y - (displacement h t r,0) ∈ Ω)
    (hM : M < ⊤) (hb : ∀ r ∈ Ioc a t, MemLp (U r) 4 volume ∧ eLpNorm (U r) 4 volume ≤ M) :
    CurlHeat V a t (moving U h t) := by
  intro r hr φ hφ
  let g := streamVelocity φ
  have hg := smoothTest_streamVelocity hφ
  have hs : SmoothTest Ω (shift g (displacement h t r)) := by
    have ht := shift_smooth hg (displacement h t r)
    refine ⟨ht.1,ht.2.1,fun y hy => ?_⟩
    simpa only [add_sub_cancel_right] using
      hav r hr (y+(displacement h t r,0)) (ht.2.2 hy)
  have H := translated_derivative hu (hi hr) hg (divV_streamVelocity hφ.1) hs
    (deriv_displacement hh t r) hM hb
  simp only [curlTest, shift_pairing]
  simpa only [add_neg_cancel, zero_mul, add_zero] using H

end Finn.Annulus
