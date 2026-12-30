-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestartIteration
public import Finn.StepExponent
public import Finn.GainLarge
public import Finn.PerturbationApply

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestartIteration

variable {Ω : Set Plane} {w : Flow} {B t₀ : ℝ}

def normFour (Ω : Set Plane) (w : Flow) (t : ℝ) :=
  (eLpNorm (w t) 4 (dx Ω)).toReal

/-- Uniform small-data L⁴ control on a whole unit interval. The estimates
are applied to the original energy perturbation at successive times. -/
theorem unit_bound (hB : 1 ≤ B) (hw : Windows Ω w B t₀) (hr : Regular Ω w) :
    ∃ η C b : ℝ, 0 < η ∧ 1 ≤ C ∧ t₀ ≤ b ∧
    ∀ s ≥ b, normFour Ω w s ≤ η → ∀ t ∈ Icc s (s+1),
      eLpNorm (w t) 4 (dx Ω) ≤ ENNReal.ofReal (C * normFour Ω w s) := by
  obtain ⟨b,hmem,hcont⟩ := hr
  obtain ⟨δ,hδ,hgain⟩ := YoungGains.short_gain B hB
  obtain ⟨η,C,hη,hC,hunit⟩ := short_to_unit (by linarith : 1 ≤ 4*B) hδ.1
  refine ⟨η,C,max t₀ b,hη,hC,le_max_left _ _,?_⟩
  intro s hs hsmall
  obtain ⟨hs₀,hsb⟩ := max_le_iff.mp hs
  let f := fun t => normFour Ω w (s+t)
  have hc : ContinuousOn f (Icc (0:ℝ) 1) := by
    refine hcont.comp (f := fun t => s+t) (by fun_prop) ?_
    exact fun t ht => mem_Ici.mpr (hsb.trans (le_add_of_nonneg_right ht.1))
  have hu : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ C*f 0 := by
    apply hunit f hc (fun _ _ => ENNReal.toReal_nonneg) (by simpa [f] using hsmall)
    intro x hx y hy M hM
    have hM₀ : 0 ≤ M := ENNReal.toReal_nonneg.trans (hM x ⟨le_rfl,hy.1.le⟩)
    have hτ : s+y-(s+x) ∈ Ioc 0 δ :=
      ⟨by linarith [hy.1],by linarith [hy.2.trans (min_le_right _ _)]⟩
    obtain ⟨hl,hq⟩ := hgain _ hτ
    have hstep := hw (s+x) (by linarith [hx.1]) (s+y) ⟨hτ.1,hτ.2.trans hδ.2⟩ 4 4
      (Or.inl ⟨rfl,rfl⟩) M hM₀
    refine StepExponent.short_step hB hM₀ (hmem _ (by linarith [hx.1] : b ≤ s+x)).eLpNorm_lt_top
      (hstep ?_) hl hq
    rintro r ⟨hr,hr'⟩
    have he := hM (r-s) ⟨by linarith, by linarith⟩
    simp only [f,normFour,add_sub_cancel] at he
    apply (ENNReal.le_ofReal_iff_toReal_le (hmem r (by linarith [hx.1])).eLpNorm_ne_top hM₀).mpr
    simpa [add_sub_cancel] using he
  intro t ht
  have hc₀ : 0 ≤ C := zero_le_one.trans hC
  have ht' := hu (t-s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  apply (ENNReal.le_ofReal_iff_toReal_le (hmem t (hsb.trans ht.1)).eLpNorm_ne_top
    (mul_nonneg hc₀ ENNReal.toReal_nonneg)).mpr
  simpa [f,normFour,add_sub_cancel] using ht'

theorem restart (hw : RestartNorm.Estimates Ω w) (hr : Regular Ω w) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ Restart.LocalSmoothing ENNReal.ofReal
      (fourth Ω w) (fun t => eLpNorm (w t) ⊤ (dx Ω)) δ C := by
  obtain ⟨B,hB,t₀,hwin⟩ := hw
  obtain ⟨η,A,b,hη,hA,hb,hunit⟩ := unit_bound hB hwin hr
  let δ := min (η^4) (1/2)
  let C := max A (16*B)
  have hC : 0 < C := lt_of_lt_of_le (zero_lt_one.trans_le hA) (le_max_left _ _)
  have hδ : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨δ,C,lt_min (by positivity) (by norm_num),hδ,hC,?_⟩
  have hlarge : Larger := @GainLarge.gain_large
  filter_upwards [eventually_ge_atTop (b+1)] with t ht
  rintro s ⟨h₁,h₂⟩ _ hsmall
  have hs : b ≤ s := by linarith
  have hne : eLpNorm (w s) 4 (dx Ω) ≠ ⊤ := by
    intro h
    simp [fourth,h] at hsmall
    exact hδ.not_ge hsmall
  have hfour : fourth Ω w s = normFour Ω w s ^ 4 := by
    rw [fourth,ite_eq_right hne]; rfl
  have hM : 0 ≤ normFour Ω w s := ENNReal.toReal_nonneg
  have hsη : normFour Ω w s ≤ η := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hη.le
    rw [← hfour]
    exact hsmall.trans (min_le_left _ _)
  let M := A * normFour Ω w s
  let N := 16*B*(M+M^2)
  have hA₀ := zero_le_one.trans hA
  have hB₀ := zero_le_one.trans hB
  have hm : 0 ≤ M := mul_nonneg hA₀ hM
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨M,N,hm,hn,?_,mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity),?_⟩
  · rw [hfour, ← Real.rpow_natCast_mul hM]
    norm_num
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  · have h8 : ∀ r ∈ Ico (s+1/4) t, eLpNorm (w r) 8 (dx Ω) ≤ ENNReal.ofReal N := by
      rintro r ⟨hr,hr'⟩
      refine gain hB hwin hlarge (hb.trans hs) ⟨by linarith,by linarith⟩
        (Or.inl ⟨rfl,rfl⟩) hm ?_
      intro z hz
      exact hunit s hs hsη z ⟨hz.1, by linarith [hz.2]⟩
    exact (gain hB hwin hlarge (by linarith : t₀ ≤ s+1/4) ⟨by linarith,by linarith⟩
      (Or.inr ⟨rfl,rfl⟩) hn h8).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end Finn.RestartIteration
