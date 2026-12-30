-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ProbeDrive
public import Finn.ProbeLoad

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

/-- Estimate before taking a subsequence. The two volume terms have
different time singularities, both integrable at the terminal time. -/
theorem volume_bound {Q : Trajectory} {t : ℝ} {g : Field}
    (b : Smoothing.Bounds K T 1 4) (hE : Lift E) (hq : Q.Solution K T E)
    (ht : t ∈ Q.I) (hg : MemLp g (4/3) volume) (hg' : eLpNorm g (4/3) volume ≤ D) :
    ‖∫ r in Ioo (t-1) t, Tested.combined K T E Q t g r‖ₑ ≤
      Smoothing.gain 1 4 * (b.B * Q.Z K) * D +
        2 * ⨆ d : Delay, load K T Q t E g d := by
  let J := Ioo (t-1) t
  let Ω := exterior K Q.a
  let L := ⨆ d : Delay, load K T Q t E g d
  let F := fun r => T.divergence Q.a Q.h t r (Q.F r)
  let S := fun r => T.projected Q.a Q.h t r (Weak.source Q E r)
  let k := fun r : ℝ => ENNReal.ofReal ((t-r)^(-(1/2):ℝ))
  have hk : Measurable k := by unfold k; fun_prop
  have h₁ : t-(t-1) ∈ Ioc (0:ℝ) 1 := by simp
  have h₂ := b.stress hq t ht _ h₁
  have h₃ := b.stress_integrated le_rfl hq ht h₁
  rw [ENNReal.ofReal_ofNat] at h₂ h₃
  calc
    _ ≤ ∫⁻ r in J, eLpNorm (F r) 4 (dx Ω) * eLpNorm g (4/3) volume + k r * L := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      have hb := b.bfin
      have hz := hq.2.2.2.2.2.2.2.1
      have := Tested.conjugate
      filter_upwards [h₂, ae_restrict_mem measurableSet_Ioo] with r hr hr'
      have hf : MemLp (F r) 4 (dx Ω) := (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
        (hr.trans_lt (by finiteness))
      have hs := b.projected hq r t (Smoothing.lag h₁ hr') _
        (Tested.source_memLp hE Q r) (Tested.source_memLp hE Q r)
      rw [ENNReal.ofReal_ofNat] at hs
      have hs' : MemLp (S r) 4 (dx Ω) :=
        (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (hs.trans_lt
          (ENNReal.mul_lt_top b.dfin (Tested.source_memLp hE Q r).eLpNorm_lt_top))
      change ‖pairing Ω (F r + S r) g‖ₑ ≤ _
      rw [Tested.pairing_add (Tested.integrable_inner hf (hg.restrict _))
        (Tested.integrable_inner hs' (hg.restrict _))]
      exact (eNorm_add_le _ _).trans (add_le_add
        ((RestartNorm.pairing_le (q := 4) (p := 4/3) _ _ _).trans
          (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _))
        (load_le K T Q t r E g hr'))
    _ ≤ _ := by
      rw [lintegral_add_right _ (hk.mul_const L),lintegral_mul_const' _ _ hg.eLpNorm_ne_top,
        lintegral_mul_const _ hk]
      have hI : (∫⁻ r in J, k r) = 2 := by
        unfold k J
        rw [Holder.lag_integral (sub_lt_self _ one_pos) (by norm_num)]
        norm_num
      rw [hI]
      exact add_le_add (mul_le_mul' h₃ hg') le_rfl

theorem drive_bound {Q : Trajectory} {t : ℝ} {g : Field} (hq : Q.Solution K T E) :
    ‖∫ r in Ioo (t-1) t, Tested.acceleration K T E Q t g r ∂Q.h.measure‖ₑ ≤
      ⨆ d : Delay, pulse K T Q t E g d := by
  let B := ⨆ d : Delay, pulse K T Q t E g d
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae
    (g := fun _ => B) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h : t-r ∈ Delay := ⟨sub_pos.mpr hr.2,by linarith [hr.1]⟩
    have he := le_iSup (fun d : Delay => pulse K T Q t E g d) ⟨t-r,h⟩
    simpa only [pulse,sub_sub_cancel,observe,Tested.acceleration,B] using he
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right' (Smoothing.drive_mass hq.2.2.1 _ _)

end Finn.Probe
