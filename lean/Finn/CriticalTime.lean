-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CriticalTimeSpec
public import Finn.CriticalTimeEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Finn.CriticalTime

/-! ## Scalar short-time control for the restart in Section 6

Write A for the initial forcing B f(s). Only values above 4A enter the
homogeneous inequality. We choose a measurable finite representative for
the integral estimates and return to the given pointwise inequality at
the end, including times in the exceptional set. -/

variable {a B s b t : ℝ} {A : ℝ≥0∞} {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ}

private def Split (A X : ℝ≥0∞) (y : ℝ) : Prop :=
  (X ≤ 4 * A ∧ y = 0) ∨ (4 * A < X ∧ ENNReal.ofReal y = X)

private theorem split_exists (A : ℝ≥0∞) (hm : AEMeasurable f (volume.restrict (Ioo s b)))
    (hi : (∫⁻ t in Ioo s b, f t ^ 4) < ⊤) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t) ∧ mass g s b < ⊤ ∧
      ∀ᵐ t ∂volume.restrict (Ioo s b), Split A (f t) (g t) := by
  let g := fun t => if 4 * A < hm.mk f t then (hm.mk f t).toReal else 0
  have gm : Measurable g := Measurable.ite
    (measurableSet_lt measurable_const hm.measurable_mk)
    hm.measurable_mk.ennreal_toReal measurable_const
  have gn (t : ℝ) : 0 ≤ g t := by
    unfold g
    split
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have gs : ∀ᵐ t ∂volume.restrict (Ioo s b), Split A (f t) (g t) := by
    filter_upwards [hm.ae_eq_mk, ae_lt_top' (hm.pow_const (4 : ℕ)) hi.ne] with t ht hfin
    have hf : f t ≠ ⊤ := by
      intro h
      simp [h] at hfin
    unfold g
    rw [← ht]
    split
    · exact Or.inr ⟨by assumption, ENNReal.ofReal_toReal hf⟩
    · exact Or.inl ⟨le_of_not_gt (by assumption), rfl⟩
  refine ⟨g, gm, gn, lt_of_le_of_lt (lintegral_mono_ae ?_) hi, gs⟩
  filter_upwards [gs] with t ht
  rcases ht with ⟨_, ht⟩ | ⟨_, ht⟩
  · simp [ht]
  · rw [ENNReal.ofReal_pow (gn t), ht]

private theorem source_split {d y : ℝ} {X : ℝ≥0∞} (hB : 0 < B)
    (hd : 0 < d) (hd' : d ≤ 1) (hA : 4 * A ≤ 1) (hy : 0 ≤ y) (hs : Split A X y) :
    ENNReal.ofReal (B * d ^ (-(1/2 : ℝ))) * X +
      ENNReal.ofReal (B * d ^ (-(3/4 : ℝ))) * X ^ 2 ≤
    ENNReal.ofReal B * ENNReal.ofReal (d ^ (-(3/4 : ℝ))) * (8 * A) +
      ENNReal.ofReal B * (ENNReal.ofReal (d ^ (-(3/4 : ℝ))) * ENNReal.ofReal (y + y ^ 2)) := by
  have hk := ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num : -(3/4 : ℝ) ≤ -(1/2 : ℝ)))
  rw [ENNReal.ofReal_mul hB.le, ENNReal.ofReal_mul hB.le, ← mul_assoc (ENNReal.ofReal B)]
  refine le_trans (add_le_add (mul_le_mul_left (mul_le_mul_right hk _) _) le_rfl) ?_
  rw [← mul_add]
  rcases hs with ⟨hx, _⟩ | ⟨_, hx⟩
  · refine le_add_right (mul_le_mul_right ?_ _)
    have hsq := pow_le_of_le_one zero_le (hx.trans hA) (by decide : (2 : ℕ) ≠ 0)
    exact (add_le_add hx (hsq.trans hx)).trans_eq (by ring)
  · refine le_add_left ?_
    rw [ENNReal.ofReal_add hy (sq_nonneg y), ENNReal.ofReal_pow hy, hx]

private theorem good_bound (ha : 0 < a) (hB : 0 < B) (hsmall : 64 * B * a = 1)
    (ht : t - s ≤ a ^ 4) (A : ℝ≥0∞) :
    (∫⁻ r in Ioo s t, ENNReal.ofReal B * ENNReal.ofReal ((t - r) ^ (-(3/4 : ℝ))) *
      (8 * A)) ≤ A := by
  have h : (∫⁻ r in Ioo s t, ENNReal.ofReal ((t - r) ^ (-(3/4 : ℝ)))) ≤
      ENNReal.ofReal (4 * a) := by
    calc
      _ = ∫⁻ r in Ioo s t, near a (t - r) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        rw [near, indicator_of_mem (show t - r ∈ Ioc 0 (a ^ 4) from
          ⟨sub_pos.mpr hr.2, (sub_le_sub le_rfl hr.1.le).trans ht⟩)]
      _ ≤ ∫⁻ r, near a (t - r) := setLIntegral_le_lintegral _ _
      _ = _ := ((volume.measurePreserving_sub_left t).lintegral_comp
        (near_meas a)).trans (near_mass ha)
  have hk : ENNReal.ofReal B * ENNReal.ofReal (4 * a) * 8 ≤ 1 := by
    rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_ofNat (n := 8),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_left (mul_le_mul_right h _) _).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_left hk A).trans_eq (one_mul _)

private theorem split_estimate (ha : 0 < a) (ha' : a ^ 4 ≤ 1) (hB : 0 < B)
    (hsmall : 64 * B * a = 1) (hb : b - s ≤ a ^ 4)
    (hA : 4 * A ≤ 1) (gn : ∀ t, 0 ≤ g t)
    (gs : ∀ᵐ r ∂volume.restrict (Ioo s b), Split A (f r) (g r)) (ht : t ≤ b)
    (hv : f t ≤ A + ∫⁻ r in Ioo s t,
      ENNReal.ofReal (B * (t - r) ^ (-(1/2 : ℝ))) * f r +
      ENNReal.ofReal (B * (t - r) ^ (-(3/4 : ℝ))) * (f r) ^ 2) :
    f t ≤ A + A + ENNReal.ofReal B * response s g t := by
  have hts := (sub_le_sub ht (le_refl s)).trans hb
  refine hv.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∫⁻ r in Ioo s t, ENNReal.ofReal B * ENNReal.ofReal ((t - r) ^ (-(3/4 : ℝ))) *
        (8 * A) + ENNReal.ofReal B * (ENNReal.ofReal ((t - r) ^ (-(3/4 : ℝ))) *
        ENNReal.ofReal (g r + g r ^ 2)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht) gs] with r hr hgr
      exact source_split hB (sub_pos.mpr hr.2)
        ((sub_le_sub le_rfl hr.1.le).trans (hts.trans ha')) hA (gn r) hgr
    _ ≤ _ := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add (good_bound ha hB hsmall hts A) le_rfl

private theorem homogeneous
    (gs : ∀ᵐ t ∂volume.restrict (Ioo s b), Split A (f t) (g t))
    (he : ∀ t ∈ Ioc s b, f t ≤ A + A + ENNReal.ofReal B * response s g t) :
    ∀ᵐ t ∂volume.restrict (Ioo s b),
      ENNReal.ofReal (g t) ≤ ENNReal.ofReal (2 * B) * response s g t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, gs] with t ht hgt
  rcases hgt with ⟨_, hz⟩ | ⟨hx, heq⟩
  · simp [hz]
  have h := he t ⟨ht.1, ht.2.le⟩
  have hle : A + A ≤ ENNReal.ofReal B * response s g t := by
    by_contra! hlt
    exact hx.not_ge (h.trans ((add_le_add le_rfl hlt.le).trans_eq (by ring)))
  rw [heq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    mul_assoc, two_mul]
  exact h.trans (add_le_add hle le_rfl)

private theorem response_zero (hm : Measurable g) (hg : ∀ t, 0 ≤ g t)
    (hz : mass g s b = 0) (ht : t ≤ b) : response s g t = 0 := by
  rw [mass, lintegral_eq_zero_iff (by fun_prop)] at hz
  rw [response, lintegral_eq_zero_iff (by fun_prop)]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht) hz] with r hr
  change ENNReal.ofReal (g r ^ 4) = 0 at hr
  have h : g r = 0 := by
    by_contra hne
    exact (ENNReal.ofReal_pos.mpr (pow_pos ((hg r).lt_of_ne (Ne.symm hne)) 4)).ne' hr
  simp [h]

/-- A finite fourth-power integral suffices for pointwise control of the
critical Volterra inequality. The time length, initial threshold and growth
factor used here are respectively (64 B)⁻⁴, (4 B)⁻¹ and 4 B. -/
theorem control : Control := by
  intro B hB
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let a := 1 / (64 * B)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := by
    unfold a
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have ha4 : a ^ 4 ≤ 1 := pow_le_one₀ ha.le ha1
  have hsmall : 64 * B * a = 1 := by
    unfold a
    field_simp
  have hC : 1 ≤ 4 * B := by linarith
  refine ⟨a ^ 4, 1 / (4 * B), 4 * B, pow_pos ha _, ha4, by positivity, hC, ?_⟩
  intro s b hsb hb f hm hi hs hv
  let A := ENNReal.ofReal B * f s
  have h4 : 4 * A = ENNReal.ofReal (4 * B) * f s := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat, mul_assoc]
  have hA : 4 * A ≤ 1 := by
    rw [h4]
    refine (mul_le_mul_right hs _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
      ENNReal.ofReal_one]
  obtain ⟨g, gm, gn, gi, gs⟩ := split_exists A hm hi
  have he (t : ℝ) (ht : t ∈ Ioc s b) :
      f t ≤ A + A + ENNReal.ofReal B * response s g t :=
    split_estimate ha ha4 hBp hsmall hb hA gn gs ht.2 (hv t ht)
  have hz := mass_zero ha hBp hsmall hsb hb gm gn gi (homogeneous gs he)
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    have h1 : 1 ≤ ENNReal.ofReal (4 * B) :=
      ENNReal.ofReal_one.ge.trans (ENNReal.ofReal_le_ofReal hC)
    exact (one_mul (f s)).symm.le.trans (mul_le_mul_left h1 _)
  · have hft := he t ⟨h, ht.2⟩
    rw [response_zero gm gn hz ht.2, mul_zero, add_zero, ← two_mul] at hft
    rw [← h4]
    exact hft.trans (mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) _)

end Finn.CriticalTime
