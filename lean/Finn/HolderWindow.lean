-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! On one unit interval it suffices to test the mild identity against
compactly supported smooth fields. No strong measurability in L∞ is used. -/

variable {K Ω : Set Plane} {a s t e : ℝ} {T : Evolution} {P : Window.Projection}
  {E : Field} {h b : Speed} {v : Flow} {F : Stress} {M D : ℝ≥0∞}

/-- The same kernel computation is used at the endpoint and in the
fractional graph norms. -/
theorem lag_integral (hst : s < t) (he : -1 < e) :
    (∫⁻ r in Ioo s t, ENNReal.ofReal ((t-r) ^ e)) =
      ENNReal.ofReal ((t-s) ^ (e+1) / (e+1)) := by
  have h := (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage
    (measurableSet_Ioo (a := 0) (b := t-s)) (f := fun r => ENNReal.ofReal (r ^ e))
    (by fun_prop)
  have hs : (fun r => t-r) ⁻¹' Ioo 0 (t-s) = Ioo s t := by
    ext r
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [hs] at h
  exact h.trans (Window.lintegral_power (sub_pos.mpr hst) he)

def source (T : Evolution) (a : ℝ) (b : Speed) (E : Field) (F : Stress) (t r : ℝ) : Field :=
  T.divergence a b t r (F r) + T.projected a b t r (Dx 0 E - lap E)

/-- Tested variation of constants for z = v + E. For b = 1 the tensor
is -v ⊗ v. For b = 0 the tensor also carries the drift. -/
def Tested (Ω : Set Plane) (T : Evolution) (a : ℝ) (b : Speed)
    (E : Field) (v : Flow) (F : Stress) (s t : ℝ) : Prop :=
  ∀ g : Field, SmoothTest Ω g →
    IntegrableOn (fun r => pairing Ω (source T a b E F t r) g) (Ioo s t) ∧
    pairing Ω (v t + E) g = pairing Ω (T.forward a b t s (v s + E)) g +
      ∫ r in Ioo s t, pairing Ω (source T a b E F t r) g

structure Endpoint (Ω : Set Plane) (T : Evolution) (a : ℝ) (E : Field) where
  A : ℝ≥0∞
  B : ℝ≥0∞
  L : ℝ≥0∞
  afin : A < ⊤
  bfin : B < ⊤
  lfin : L < ⊤
  initial : ∀ b, MeasurableSpeed b → ∀ s t, t-s = 1 →
    ∀ f : Field, MemLp f 4 (dx Ω) → Solenoidal Ω f →
      eLpNorm (T.forward a b t s f) ⊤ (dx Ω) ≤ A * eLpNorm f 4 (dx Ω)
  inhom : ∀ b, MeasurableSpeed b → ∀ s t, t-s ∈ Ioc 0 1 →
    ∀ F : Stress, MemLp (F s) 3 (dx Ω) →
      eLpNorm (source T a b E F t s) ⊤ (dx Ω) ≤
        ENNReal.ofReal ((t-s)^(-5/6:ℝ)) * (B * (tensorNorm Ω (F s) 3 + L))

/-- The Helmholtz projection is applied only to the smooth lift source. -/
theorem endpoint (hw : Window K T) (hp : Window.Helmholtz K P)
    (hid : Smoothing.Projected K T P) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hE : Lift E) :
    Nonempty (Endpoint (exterior K a) T a E) := by
  let Ω := exterior K a
  obtain ⟨A,_,h₄⟩ := hw 1 one_pos 4 (by norm_num) ⊤ le_top
  obtain ⟨B,hB,h₃⟩ := hw 1 one_pos 3 (by norm_num) ⊤ le_top
  obtain ⟨_,_,hP⟩ := hp 3 (by norm_num)
  simp only [ENNReal.ofReal_ofNat] at h₄ h₃ hP
  let f := Dx 0 E - lap E
  obtain ⟨hf,hs,_⟩ := hP a ha f (Difference.lift_source_memLp hE _)
  refine ⟨⟨ENNReal.ofReal A, ENNReal.ofReal B, eLpNorm (P a f) 3 (dx Ω),
    ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top, hf.eLpNorm_lt_top, ?_, ?_⟩⟩
  · intro b hb s t hst g hg hsol
    have h := ((h₄ a ha b hb s t (by simp [hst])).1 g hg hsol).1
    rwa [hst,decay,Real.one_rpow,mul_one] at h
  intro b hb s t hst F hF
  have hc := h₃ a ha b hb s t hst
  have hd := hc.2 (by norm_num) _ hF
  have hl := (hc.1 _ hf hs).1
  have he : decay (t-s) 3 ⊤ (1/2) = (t-s)^(-5/6:ℝ) := by
    norm_num [decay]
  have he' : decay (t-s) 3 ⊤ 0 ≤ (t-s)^(-5/6:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hst.1 hst.2 (by norm_num)
  unfold source
  rw [← mul_assoc, mul_comm _ (ENNReal.ofReal B),
    ← ENNReal.ofReal_mul hB.le, mul_add]
  rw [he] at hd
  refine (eLpNorm_add_le le_top).trans (add_le_add hd ?_)
  rw [eLpNorm_congr_ae (hid a ha b hb s t (sub_pos.mp hst.1) f
    (Difference.lift_source_memLp hE 2))]
  exact hl.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left he' hB.le)) _)

namespace Endpoint

variable (c : Endpoint Ω T a E)

/-- A is the unit-time 4 → ∞ constant. B is the 3 → ∞ constant and
L is the L³ norm of the projected lift source. -/
def bound (M D : ℝ≥0∞) :=
  c.A * (4 * M + eLpNorm E 4 (dx Ω)) +
    6 * (c.B * (D + c.L)) + eLpNorm E ⊤ (dx Ω)

theorem finite (hE : Lift E) (hM : M < ⊤) (hD : D < ⊤) : c.bound M D < ⊤ := by
  have h₁ := c.afin
  have h₂ := c.bfin
  have h₃ := c.lfin
  have h₄ := (lift_mem Ω hE 4).eLpNorm_lt_top
  have h₅ := (lift_mem Ω hE ⊤).eLpNorm_lt_top
  unfold bound
  finiteness

theorem oneUnit (ho : IsOpen Ω) (hE : Lift E) (hb : MeasurableSpeed b)
    (hst : t-s = 1) (hM : M < ⊤) (hD : D < ⊤)
    (hs : Slice Ω E (v s) M) (ht : MemLp (v t) 2 (dx Ω))
    (hd : ∀ r ∈ Ioo s t, MemLp (F r) 3 (dx Ω) ∧ tensorNorm Ω (F r) 3 ≤ D)
    (hm : Tested Ω T a b E v F s t) : eLpNorm (v t) ⊤ (dx Ω) ≤ c.bound M D := by
  let H := c.B * (D + c.L)
  have hH : H < ⊤ := ENNReal.mul_lt_top c.bfin (ENNReal.add_lt_top.mpr ⟨hD,c.lfin⟩)
  have hi := c.initial b hb s t hst _ ((hs.four_mem hM).add (lift_mem Ω hE 4)) hs.sol
  have he : v t = v t + E - E := (add_sub_cancel_right _ _).symm
  rw [he]
  refine (eLpNorm_sub_le le_top).trans (add_le_add ?_ le_rfl)
  apply RestartNorm.norm_le_of_smooth (p := 1) ho (ht.add (lift_mem Ω hE 2)) (by norm_num)
  intro g hg
  have hgm : MemLp g 1 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  rw [(hm g hg).2,add_mul]
  refine (eNorm_add_le _ _).trans (add_le_add ((Window.pairing_top_le hgm).trans
    (mul_le_mul_left (hi.trans (mul_le_mul_right ((eLpNorm_add_le (by norm_num)).trans
      (add_le_add hs.four le_rfl)) _)) _)) ?_)
  have hk : (∫⁻ r in Ioo s t, ENNReal.ofReal ((t-r)^(-5/6:ℝ))) = 6 := by
    rw [lag_integral (by linarith : s < t) (by norm_num), hst, Real.one_rpow]
    norm_num
  rw [← hk, ← lintegral_mul_const' _ _ hH.ne, ← lintegral_mul_const' _ _ hgm.eLpNorm_lt_top.ne]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hlag : t-r ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hr.2, (sub_le_sub_left hr.1.le _).trans hst.le⟩
  exact (Window.pairing_top_le hgm).trans (mul_le_mul_left
    ((c.inhom b hb r t hlag F (hd r hr).1).trans (mul_le_mul_right
      (mul_le_mul_right (add_le_add (hd r hr).2 le_rfl) _) _)) _)

end Endpoint
end Finn.Holder
