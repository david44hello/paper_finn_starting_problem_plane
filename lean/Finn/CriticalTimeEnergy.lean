-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CriticalTimeKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Finn.CriticalTime

/-- The common majorant of the two Volterra terms on the large-value set.
Only positive lags of length at most one are used. -/
def response (s : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo s t, ENNReal.ofReal ((t - r) ^ (-(3/4 : ℝ))) *
    ENNReal.ofReal (g r + (g r) ^ 2)

def mass (g : ℝ → ℝ) (s u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo s u, ENNReal.ofReal ((g t) ^ 4)

variable {a s u : ℝ} {g : ℝ → ℝ}

private theorem row_bound (ha : 0 < a) (hu : u - s ≤ a ^ 4)
    (hm : Measurable g) (hg : ∀ t, 0 ≤ g t) {t : ℝ} (ht : t ∈ Ioo s u) :
    response s g t * ENNReal.ofReal (g t ^ 3) ≤
      ENNReal.ofReal (10 * a) * ENNReal.ofReal (g t ^ 4) +
      (∫⁻ r in Ioo s u, weight a (g r) (t - r)) +
      ENNReal.ofReal (1 / a ^ 3) * ENNReal.ofReal (g t ^ 4) * mass g s u := by
  rw [response, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ r in Ioo s t, weight a (g t) (t - r) + weight a (g r) (t - r) +
        ENNReal.ofReal (1 / a ^ 3) * ENNReal.ofReal (g t ^ 4) * ENNReal.ofReal (g r ^ 4) := by
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      exact pair_bound ha (sub_pos.mpr hr.2)
        ((sub_le_sub ht.2.le hr.1.le).trans hu) (hg _) (hg _)
    _ ≤ ∫⁻ r in Ioo s u, weight a (g t) (t - r) + weight a (g r) (t - r) +
        ENNReal.ofReal (1 / a ^ 3) * ENNReal.ofReal (g t ^ 4) * ENNReal.ofReal (g r ^ 4) :=
      lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le)
    _ ≤ _ := by
      rw [lintegral_add_right _ (by fun_prop),
        lintegral_add_left (weight_meas _ measurable_const (by fun_prop)),
        lintegral_const_mul _ (by fun_prop)]
      refine add_le_add (add_le_add ?_ le_rfl) le_rfl
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      exact ((volume.measurePreserving_sub_left t).lintegral_comp
        (weight_meas a measurable_const measurable_id)).trans (weight_mass ha (hg t))

private theorem column_bound (ha : 0 < a) (hm : Measurable g) (hg : ∀ t, 0 ≤ g t) :
    (∫⁻ t in Ioo s u, ∫⁻ r in Ioo s u, weight a (g r) (t - r)) ≤
      ENNReal.ofReal (10 * a) * mass g s u := by
  rw [lintegral_lintegral_swap, mass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine lintegral_mono fun r => (setLIntegral_le_lintegral _ _).trans_eq ?_
    exact ((measurePreserving_sub_right volume r).lintegral_comp
      (weight_meas a measurable_const measurable_id)).trans (weight_mass ha (hg r))
  · exact (weight_meas a (hm.comp measurable_snd)
      (measurable_fst.sub measurable_snd)).aemeasurable

/-- Testing against the cube and using Tonelli gives the critical
estimate with an arbitrarily small linear coefficient. -/
theorem response_bound (ha : 0 < a) (hu : u - s ≤ a ^ 4)
    (hm : Measurable g) (hg : ∀ t, 0 ≤ g t) :
    (∫⁻ t in Ioo s u, response s g t * ENNReal.ofReal (g t ^ 3)) ≤
      ENNReal.ofReal (10 * a) * mass g s u + ENNReal.ofReal (10 * a) * mass g s u +
      ENNReal.ofReal (1 / a ^ 3) * mass g s u * mass g s u := by
  refine (setLIntegral_mono' measurableSet_Ioo
    (fun t ht => row_bound ha hu hm hg (t := t) ht)).trans ?_
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop)]
  exact add_le_add (add_le_add le_rfl (column_bound ha hm hg)) le_rfl

variable {B b : ℝ}

private theorem energy_le (ha : 0 < a) (hu : u - s ≤ a ^ 4)
    (hm : Measurable g) (hg : ∀ t, 0 ≤ g t)
    (he : ∀ᵐ t ∂volume.restrict (Ioo s u),
      ENNReal.ofReal (g t) ≤ ENNReal.ofReal (2 * B) * response s g t) :
    mass g s u ≤ ENNReal.ofReal (2 * B) *
      (ENNReal.ofReal (10 * a) * mass g s u + ENNReal.ofReal (10 * a) * mass g s u +
      ENNReal.ofReal (1 / a ^ 3) * mass g s u * mass g s u) := by
  refine le_trans ?_ (mul_le_mul_right (response_bound ha hu hm hg) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mass]
  refine lintegral_mono_ae ?_
  filter_upwards [he] with t ht
  rw [show (g t) ^ 4 = g t * (g t) ^ 3 by ring, ENNReal.ofReal_mul (hg t), ← mul_assoc]
  exact mul_le_mul_left ht _

private theorem mass_continuous (hm : Measurable g) (hi : mass g s b < ⊤) :
    ContinuousOn (fun u => (mass g s u).toReal) (Icc s b) := by
  let F := fun t => ENNReal.ofReal (g t ^ 4)
  have hF : Measurable F := by unfold F; fun_prop
  have hi' : IntegrableOn (fun t => (F t).toReal) (Icc s b) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact integrable_toReal_of_lintegral_ne_top hF.aemeasurable hi.ne
  refine (intervalIntegral.continuousOn_primitive hi').congr fun u _ => ?_
  rw [mass, restrict_Ioo_eq_restrict_Ioc]
  exact (integral_toReal hF.aemeasurable (ae_of_all _ fun t => ENNReal.ofReal_lt_top)).symm

private theorem energy_gap {E : ℝ≥0∞} (ha : 0 < a) (hB : 0 < B)
    (hsmall : 64 * B * a = 1) (hfin : E < ⊤)
    (he : E ≤ ENNReal.ofReal (2 * B) *
      (ENNReal.ofReal (10 * a) * E + ENNReal.ofReal (10 * a) * E +
      ENNReal.ofReal (1 / a ^ 3) * E * E)) (hpos : 0 < E.toReal) :
    a ^ 4 < E.toReal := by
  have h := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * B),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 10 * a),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / a ^ 3)] at h
  by_contra! hle
  have hk : 1 / a ^ 3 * E.toReal ≤ a := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    convert hle using 1
    ring
  have h' : E.toReal ≤ 2 * B * (10 * a * E.toReal + 10 * a * E.toReal + a * E.toReal) :=
    h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hk hpos.le)) (by positivity))
  nlinarith only [h', congrArg (fun z => z * E.toReal) hsmall, hpos]

/-- A homogeneous inequality on the large-value set forces it to have
zero mass. Only the primitive of the fourth power needs to be continuous. -/
theorem mass_zero (ha : 0 < a) (hB : 0 < B) (hsmall : 64 * B * a = 1)
    (hsb : s ≤ b) (hb : b - s ≤ a ^ 4)
    (hm : Measurable g) (hg : ∀ t, 0 ≤ g t) (hi : mass g s b < ⊤)
    (he : ∀ᵐ t ∂volume.restrict (Ioo s b),
      ENNReal.ofReal (g t) ≤ ENNReal.ofReal (2 * B) * response s g t) :
    mass g s b = 0 := by
  by_contra hne
  let c := min (a ^ 4) (mass g s b).toReal
  have hc : 0 < c := lt_min (pow_pos ha _) (ENNReal.toReal_pos hne hi.ne)
  have hc' : c ∈ Icc (mass g s s).toReal (mass g s b).toReal := by
    exact ⟨by simpa [mass] using hc.le, min_le_right _ _⟩
  obtain ⟨u, hu, huc⟩ := intermediate_value_Icc hsb (mass_continuous hm hi) hc'
  have hsub : Ioo s u ⊆ Ioo s b := Ioo_subset_Ioo_right hu.2
  have hfin : mass g s u < ⊤ := (lintegral_mono_set hsub).trans_lt hi
  have hE := energy_le ha ((sub_le_sub hu.2 (le_refl s)).trans hb) hm hg
    (ae_restrict_of_ae_restrict_of_subset hsub he)
  have hgap := energy_gap ha hB hsmall hfin hE (hc.trans_eq huc.symm)
  exact (not_lt_of_ge (min_le_left _ _)) (hgap.trans_eq huc)

end Finn.CriticalTime
