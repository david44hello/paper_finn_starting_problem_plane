-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Window

/-! The scalar Volterra step in Lemma 2. The unknown needs only a
finite weighted bound on the interval. The constant in this preliminary
bound is eliminated by exponential damping. -/

theorem lintegral_power {τ e : ℝ} (ht : 0 < τ) (he : -1 < e) :
    ∫⁻ u in Ioo 0 τ, ENNReal.ofReal (u ^ e) =
      ENNReal.ofReal (τ ^ (e+1) / (e+1)) := by
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr he
  rw [← ofReal_integral_eq_lintegral_ofReal hi, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl he),
    Real.zero_rpow (by linarith : e+1 ≠ 0), sub_zero]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (Real.rpow_pos_of_pos hu.1 _).le

private theorem reflected_power {t e : ℝ} (ht : 0 < t) (he : -1 < e) :
    ∫⁻ u in Ioo 0 t, ENNReal.ofReal ((t-u) ^ e) =
      ENNReal.ofReal (t ^ (e+1) / (e+1)) := by
  have h := (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage
    (measurableSet_Ioo (a := 0) (b := t)) (f := fun u => ENNReal.ofReal (u ^ e)) (by fun_prop)
  have hs : (fun x => t-x) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hs] at h
  exact h.trans (lintegral_power ht he)

private theorem split_kernel {t u e : ℝ} (hu : u ∈ Ioo 0 t) (he : 0 ≤ e) :
    (t-u) ^ (-e) * u ^ (-(1/2:ℝ)) ≤
      (t/2) ^ (-e) * u ^ (-(1/2:ℝ)) + (t/2) ^ (-(1/2:ℝ)) * (t-u) ^ (-e) := by
  have h1 := hu.1
  have h2 := sub_pos.mpr hu.2
  have ht := h1.trans hu.2
  rcases le_total u (t/2) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)) (by positivity)

private theorem scale_integral {t : ℝ} (ht : 0 < t) (e d : ℝ) :
    (t/2) ^ e * (t ^ (d+1) / (d+1)) =
      ((1/2:ℝ) ^ e / (d+1)) * t ^ (e+d+1) := by
  rw [show t/2 = (1:ℝ)/2*t by ring, Real.mul_rpow (by norm_num) ht.le,
    add_assoc, Real.rpow_add ht e (d+1)]
  ring

/-- An elementary two-sided power convolution bound, with constants uniform
in t. Only the second singularity is fixed at order one half. -/
theorem beta_bound {e : ℝ} (he : 0 ≤ e) (he' : e < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t →
      (∫⁻ u in Ioo 0 t, ENNReal.ofReal ((t-u) ^ (-e)) *
        ENNReal.ofReal (u ^ (-(1/2:ℝ)))) ≤ ENNReal.ofReal (B * t ^ (1/2-e)) := by
  let C (x y : ℝ) := (1/2:ℝ) ^ (-x) / (-y+1)
  have h : 0 < -e+1 := by linarith
  refine ⟨C e (1/2) + C (1/2) e, by unfold C; positivity, ?_⟩
  intro t ht
  calc
    _ ≤ ∫⁻ u in Ioo 0 t,
        ENNReal.ofReal ((t/2) ^ (-e)) * ENNReal.ofReal (u ^ (-(1/2:ℝ))) +
        ENNReal.ofReal ((t/2) ^ (-(1/2:ℝ))) * ENNReal.ofReal ((t-u) ^ (-e)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu' := sub_pos.mpr hu.2
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal (split_kernel hu he)).trans ENNReal.ofReal_add_le
    _ = _ := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_power ht (by norm_num), reflected_power ht (by linarith),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), scale_integral ht, scale_integral ht,
        show -e + -(1/2:ℝ) + 1 = 1/2-e by ring,
        show -(1/2:ℝ) + -e + 1 = 1/2-e by ring, ← add_mul]


private def weight (D t : ℝ) : ℝ := t ^ (1/2:ℝ) * Real.exp (-(D ^ 4) * t)

private theorem weight_pos {D t : ℝ} (ht : 0 < t) : 0 < weight D t := by
  unfold weight
  positivity

private theorem exp_damping {D w : ℝ} (hd : 0 < D) (hw : 0 < w) :
    Real.exp (-(D ^ 4) * w) ≤ D⁻¹ * w ^ (-(1/4:ℝ)) := by
  have h : (D ^ 4 * w) ^ (1/4:ℝ) ≤ Real.exp (D ^ 4 * w) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rcases le_total (D ^ 4 * w) 1 with h | h
    · have hp : 0 < D ^ 4 * w := by positivity
      exact (Real.rpow_le_one hp.le h (by norm_num)).trans (by linarith)
    · exact (Real.rpow_le_self_of_one_le h (by norm_num)).trans (by linarith)
  rw [Real.mul_rpow (by positivity) hw.le, ← Real.rpow_natCast_mul hd.le,
    show (↑(4:ℕ):ℝ) * (1/4) = 1 by norm_num, Real.rpow_one] at h
  rw [neg_mul, Real.exp_neg, Real.rpow_neg hw.le, ← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h

private theorem weight_estimate {D t u : ℝ} (hd : 0 < D) (hu : u ∈ Ioo 0 t) :
    weight D t * (t-u) ^ (-(1/2:ℝ)) ≤
      (t ^ (1/2:ℝ) * D⁻¹) * ((t-u) ^ (-(3/4:ℝ)) * u ^ (-(1/2:ℝ))) * weight D u := by
  have hw := sub_pos.mpr hu.2
  have hu' := hu.1
  have ht := hu'.trans hu.2
  have he : Real.exp (-(D ^ 4)*t) =
      Real.exp (-(D ^ 4)*(t-u)) * Real.exp (-(D ^ 4)*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold weight
  rw [he]
  calc
    _ ≤ t ^ (1/2:ℝ) * (D⁻¹ * (t-u) ^ (-(1/4:ℝ)) * Real.exp (-(D ^ 4)*u)) *
        (t-u) ^ (-(1/2:ℝ)) := by gcongr; exact exp_damping hd hw
    _ = _ := by
      rw [show -(3/4:ℝ) = -(1/4:ℝ) + -(1/2:ℝ) by norm_num, Real.rpow_add hw,
        Real.rpow_neg hu'.le]
      have hn := (Real.rpow_pos_of_pos hu' (1/2:ℝ)).ne'
      field_simp

private theorem damped_convolution {k B D t : ℝ} (hb : 0 < B) (hd : 0 < D)
    (ht : t ∈ Ioc 0 k) {X : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hm : M < ⊤)
    (hX : ∀ u ∈ Ioc 0 k, ENNReal.ofReal (weight D u) * X u ≤ M)
    (hβ : (∫⁻ u in Ioo 0 t, ENNReal.ofReal ((t-u) ^ (-(3/4:ℝ))) *
      ENNReal.ofReal (u ^ (-(1/2:ℝ)))) ≤ ENNReal.ofReal (B * t ^ (1/2-3/4:ℝ))) :
    ENNReal.ofReal (weight D t) * (∫⁻ u in Ioo 0 t,
        ENNReal.ofReal ((t-u) ^ (-(1/2:ℝ))) * X u) ≤
      ENNReal.ofReal (D⁻¹ * B * k ^ (1/4:ℝ)) * M := by
  have ht' := ht.1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ u in Ioo 0 t, ENNReal.ofReal (t ^ (1/2:ℝ) * D⁻¹) *
        (ENNReal.ofReal ((t-u) ^ (-(3/4:ℝ))) * ENNReal.ofReal (u ^ (-(1/2:ℝ)))) * M := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu' := hu.1
      have hw := sub_pos.mpr hu.2
      refine le_trans ?_ (mul_le_mul_right (hX u ⟨hu', hu.2.le.trans ht.2⟩) _)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (weight_pos ht').le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (weight_estimate hd hu)) _
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ hm.ne, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_left ((mul_le_mul_right hβ _).trans ?_) _
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = D⁻¹ * B * t ^ (1/4:ℝ) := by
          rw [show (1/4:ℝ) = 1/2 + (1/2-3/4) by norm_num, Real.rpow_add ht']
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht'.le ht.2 (by norm_num)) (by positivity)


private theorem absorb {C : ℝ} {A M : ℝ≥0∞} (hc : 0 < C) (ha : A < ⊤) (hm : M < ⊤)
    (h : M ≤ ENNReal.ofReal C * A + ENNReal.ofReal (1/2) * M) :
    M ≤ ENNReal.ofReal (2*C) * A := by
  have h1 := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha
    (a := ENNReal.ofReal C)
  have h2 := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm
    (a := ENNReal.ofReal (1/2))
  have h' := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h1, h2⟩).ne h
  rw [ENNReal.toReal_add h1.ne h2.ne, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] at h'
  apply (ENNReal.toReal_le_toReal hm.ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha).ne).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  linarith

private theorem weight_initial {C D t : ℝ} (ht : 0 < t) (hc : 0 < C) :
    weight D t * (C * t ^ (-(1/2:ℝ))) ≤ C := by
  have h : Real.exp (-(D ^ 4) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  unfold weight
  rw [Real.rpow_neg ht.le]
  calc
    _ ≤ t ^ (1/2:ℝ) * 1 * (C * (t ^ (1/2:ℝ))⁻¹) := by gcongr
    _ = C := by have := Real.rpow_pos_of_pos ht (1/2:ℝ); field_simp

/-- A weakly singular Gronwall inequality. The preliminary bound can depend
on X, but the final coefficient depends only on k and C. No smallness of k
or measurability in time is needed for this comparison of upper bounds. -/
theorem volterra {k C : ℝ} (hk : 0 < k) (hc : 0 < C) :
    ∃ L : ℝ, 0 < L ∧ ∀ (A : ℝ≥0∞), A < ⊤ → ∀ X : ℝ → ℝ≥0∞,
      (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Ioc 0 k, ENNReal.ofReal (t ^ (1/2:ℝ)) * X t ≤ M) →
      (∀ t ∈ Ioc 0 k, X t ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * A +
        ENNReal.ofReal C * ∫⁻ u in Ioo 0 t, ENNReal.ofReal ((t-u) ^ (-(1/2:ℝ))) * X u) →
      ∀ t ∈ Ioc 0 k, X t ≤ ENNReal.ofReal (L * t ^ (-(1/2:ℝ))) * A := by
  obtain ⟨B, hb, hβ⟩ := beta_bound (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  let D := 2 * C * B * k ^ (1/4:ℝ)
  have hd : 0 < D := by unfold D; positivity
  have hd' : C * (D⁻¹ * B * k ^ (1/4:ℝ)) = 1/2 := by
    have := Real.rpow_pos_of_pos hk (1/4:ℝ)
    unfold D
    field_simp
  refine ⟨2 * C * Real.exp (D ^ 4 * k), by positivity, ?_⟩
  rintro A ha X ⟨M₀, hm₀, hpre⟩ hX
  let M := ⨆ t ∈ Ioc 0 k, ENNReal.ofReal (weight D t) * X t
  have hm : M < ⊤ := by
    refine lt_of_le_of_lt (iSup₂_le fun t ht => le_trans ?_ (hpre t ht)) hm₀
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have ht' := ht.1
    unfold weight
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have hle (t : ℝ) (ht : t ∈ Ioc 0 k) : ENNReal.ofReal (weight D t) * X t ≤ M :=
    le_iSup₂_of_le t ht le_rfl
  have hmain : M ≤ ENNReal.ofReal (2*C) * A := by
    apply absorb hc ha hm
    refine iSup₂_le fun t ht => ?_
    refine (mul_le_mul_right (hX t ht) _).trans ?_
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (weight_pos ht.1).le, mul_left_comm
      (ENNReal.ofReal (weight D t)) (ENNReal.ofReal C)]
    apply add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (weight_initial ht.1 hc)) _)
    refine (mul_le_mul_right (damped_convolution hb hd ht hm hle (hβ _ ht.1)) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, hd']
  intro t ht
  have hw : 0 < weight D t := weight_pos ht.1
  have ht' := ht.1
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top).mp
  refine ((hle t ht).trans hmain).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hw.le]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have he : 1 ≤ Real.exp (-(D ^ 4) * t) * Real.exp (D ^ 4 * k) := by
    rw [← Real.exp_add, Real.one_le_exp_iff, neg_mul]
    linarith [mul_le_mul_of_nonneg_left ht.2 (show (0:ℝ) ≤ D ^ 4 by positivity)]
  calc
    _ ≤ 2 * C * (Real.exp (-(D ^ 4) * t) * Real.exp (D ^ 4 * k)) :=
      le_mul_of_one_le_right (by positivity) he
    _ = _ := by
      have := Real.rpow_pos_of_pos ht' (1/2:ℝ)
      rw [weight, Real.rpow_neg ht'.le]
      field_simp


/-- Upgrade the diagonal half-power bound to any output with an integrable
Stokes singularity. The difference in the time powers is always one half. -/
theorem duhamel_gain {k C L e : ℝ} (hk : 0 < k) (hc : 0 < C) (hl : 0 < L)
    (he : 0 ≤ e) (he' : e < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (A : ℝ≥0∞), A < ⊤ → ∀ X : ℝ → ℝ≥0∞,
      (∀ u ∈ Ioc 0 k, X u ≤ ENNReal.ofReal (L * u ^ (-(1/2:ℝ))) * A) →
      ∀ t ∈ Ioc 0 k,
      ENNReal.ofReal (C * t ^ (-e)) * A +
        ENNReal.ofReal C * (∫⁻ u in Ioo 0 t, ENNReal.ofReal ((t-u) ^ (-e)) * X u) ≤
        ENNReal.ofReal (D * t ^ (-e)) * A := by
  obtain ⟨B, hb, hβ⟩ := beta_bound he he'
  refine ⟨C + C * B * L * k ^ (1/2:ℝ), by positivity, ?_⟩
  intro A ha X hx t ht
  have ht' := ht.1
  have h : (∫⁻ u in Ioo 0 t, ENNReal.ofReal ((t-u) ^ (-e)) * X u) ≤
      ENNReal.ofReal (B * t ^ (1/2-e)) * (ENNReal.ofReal L * A) := by
    refine le_trans ?_ (mul_le_mul_left (hβ _ ht.1) _)
    rw [← lintegral_mul_const' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha).ne]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine (mul_le_mul_right (hx _ ⟨hu.1, hu.2.le.trans ht.2⟩) _).trans ?_
    rw [ENNReal.ofReal_mul hl.le]
    exact le_of_eq (by ac_rfl)
  refine (add_le_add le_rfl (mul_le_mul_right h _)).trans ?_
  rw [← mul_assoc (ENNReal.ofReal (B * _)), ← mul_assoc (ENNReal.ofReal C),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc.le,
    ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul, sub_eq_add_neg, Real.rpow_add ht']
  have hm := Real.rpow_le_rpow ht'.le ht.2 (by norm_num : (0:ℝ) ≤ 1/2)
  calc
    _ = C * t ^ (-e) + C * B * L * t ^ (1/2:ℝ) * t ^ (-e) := by ring
    _ ≤ _ := by gcongr

end Finn.Window
