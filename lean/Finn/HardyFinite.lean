-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

private def hardyWeight (a b x : ℝ) : ℝ :=
  if |x| ≤ 1 then (1 / 2 : ℝ) ^ a * |x| ^ b else |x| ^ (a + b)

private lemma hardyWeight_nonneg (a b x : ℝ) :
    0 ≤ hardyWeight a b x := by
  unfold hardyWeight
  split <;> positivity

private lemma hardyWeight_bound {a b x y : ℝ} (ha : a < 0)
    (hxy : |x| ≤ |y|) (hs : 1 ≤ |x| + |y|) :
    |y| ^ a * |x| ^ b ≤ hardyWeight a b x := by
  unfold hardyWeight
  split_ifs with hx
  · have hy : (1 / 2 : ℝ) ≤ |y| := by linarith
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hy ha.le)
      (Real.rpow_nonneg (abs_nonneg x) b)
  · have hx' : 0 < |x| := by linarith
    rw [Real.rpow_add hx']
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hx' hxy ha.le)
      (Real.rpow_nonneg (abs_nonneg x) b)

private lemma hardy_reflect {f : ℝ → ℝ} (hf : Integrable f) (c : ℝ) :
    Integrable (fun x : ℝ => f (c - x)) := by
  exact hf.comp_sub_left c

open intervalIntegral in
private lemma hardyWeight_integrable_pos (a b : ℝ) (hb : -1 < b)
    (hs : a + b < -1) :
    IntegrableOn (hardyWeight a b) (Ioi 0) := by
  have hpow : IntegrableOn (fun x : ℝ => x ^ b) (Ioc 0 1) := by
    have hi : IntervalIntegrable (fun x : ℝ => x ^ b) volume 0 1 := by
      exact intervalIntegrable_rpow' hb
    exact hi.1
  have hmul : IntegrableOn
      (fun x : ℝ => (1 / 2 : ℝ) ^ a * x ^ b) (Ioc 0 1) :=
    hpow.const_mul ((1 / 2 : ℝ) ^ a)
  have hsmall : IntegrableOn (hardyWeight a b) (Ioc 0 1) := by
    refine hmul.congr_fun ?_ measurableSet_Ioc
    intro x hx
    simp only [hardyWeight, abs_of_pos hx.1, ite_eq_left hx.2]
  have htail : IntegrableOn (fun x : ℝ => x ^ (a + b)) (Ioi 1) := by
    apply integrableOn_Ioi_rpow_of_lt <;> linarith
  have hlarge : IntegrableOn (hardyWeight a b) (Ioi 1) := by
    refine htail.congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx' : 1 < x := hx
    simp only [hardyWeight, abs_of_pos (zero_lt_one.trans hx'),
      ite_eq_right (not_le.mpr hx')]
  refine (hsmall.union hlarge).mono_set ?_
  intro x hx
  rcases le_or_gt x 1 with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr h

private lemma hardyWeight_integrable (a b : ℝ) (hb : -1 < b)
    (hb' : b < 0) (hs : a + b < -1) :
    Integrable (hardyWeight a b) := by
  let f : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (hardyWeight a b)
  have hf : Integrable f :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (hardyWeight_integrable_pos a b hb hs)
  have hn : Integrable (fun x : ℝ => f (-x)) := by
    simpa only [zero_sub] using hardy_reflect hf 0
  refine (hf.add hn).congr ?_
  filter_upwards with x
  change f x + f (-x) = hardyWeight a b x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [f, hardyWeight, hx, not_lt.mpr hx.le]
  · subst x
    simp [f, hardyWeight, Real.zero_rpow hb'.ne]
  · simp [f, hx, not_lt.mpr hx.le]

theorem hardy_power_finite (a b : ℝ) (ha : -1 < a) (ha' : a < 0)
    (hb : -1 < b) (hb' : b < 0) (hs : a+b < -1) :
    (∫⁻ z : ℝ, ENNReal.ofReal (|1-z| ^ a * |z| ^ b)) ≠ ⊤ := by
  have h₁ : Integrable (hardyWeight a b) :=
    hardyWeight_integrable a b hb hb' hs
  have h₂ : Integrable (fun z : ℝ => hardyWeight b a (1 - z)) :=
    hardy_reflect (hardyWeight_integrable b a ha ha' (by linarith)) 1
  have hmajor : Integrable (fun z : ℝ =>
      hardyWeight a b z + hardyWeight b a (1 - z)) :=
    h₁.add h₂
  have hnonneg : 0 ≤ᵐ[volume] (fun z : ℝ =>
      hardyWeight a b z + hardyWeight b a (1 - z)) := by
    filter_upwards with z
    exact add_nonneg (hardyWeight_nonneg a b z)
      (hardyWeight_nonneg b a (1 - z))
  have hfin : (∫⁻ z : ℝ,
      ENNReal.ofReal (hardyWeight a b z + hardyWeight b a (1 - z))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hnonneg).mp hmajor.2
  refine ne_top_of_le_ne_top hfin.ne (lintegral_mono ?_)
  intro z
  change ENNReal.ofReal (|1 - z| ^ a * |z| ^ b) ≤
    ENNReal.ofReal (hardyWeight a b z + hardyWeight b a (1 - z))
  apply ENNReal.ofReal_le_ofReal
  have hsum : 1 ≤ |z| + |1 - z| := by
    calc
      (1 : ℝ) = |z + (1 - z)| := by
        rw [show z + (1 - z) = 1 by ring, abs_one]
      _ ≤ |z| + |1 - z| := abs_add_le _ _
  rcases le_total |z| |1 - z| with h | h
  · exact le_add_of_le_of_nonneg
      (hardyWeight_bound (b := b) ha' h hsum)
      (hardyWeight_nonneg b a (1 - z))
  · rw [mul_comm]
    exact le_add_of_nonneg_of_le
      (hardyWeight_nonneg a b z)
      (hardyWeight_bound (b := a) hb' h (by linarith))

end Finn
