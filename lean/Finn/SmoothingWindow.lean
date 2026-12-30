-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SmoothingSpace
public import Finn.Window
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Smoothing

/-! Estimates for the integrands in (9). Only the two smooth lift sources
use projected evolution. They belong to L² as well as the target space. -/

variable {K : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : Trajectory} {k r s t : ℝ}

/-- The projected operator is the forward flow after Helmholtz projection.
Only the L² identity is needed, even at higher output exponents. -/
def Projected (K : Set Plane) (T : Evolution) (P : Window.Projection) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    ∀ f : Field, MemLp f 2 (dx (exterior K a)) →
      T.projected a h t s f =ᵐ[dx (exterior K a)] T.forward a h t s (P a f)

/-- Time exponent of the stress, equal to -17/24 at r = 8. -/
def exponent (r : ℝ) : ℝ := -(1/2 + 1/3 - 1/r)

theorem exponent_gt (hr : 4 ≤ r) : -1 < exponent r := by
  have : 0 < 1/r := by positivity
  unfold exponent
  linarith

/-- The time integration is in the original variable of (9). -/
theorem stress_integral (hr : 4 ≤ r) (hst : s < t) :
    (∫⁻ u in Ioo s t, ENNReal.ofReal ((t-u) ^ exponent r)) =
      ENNReal.ofReal ((t-s) ^ (exponent r + 1) / (exponent r + 1)) := by
  have h := (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage
    (measurableSet_Ioo (a := 0) (b := t-s)) (f := fun u => ENNReal.ofReal (u ^ exponent r))
    (by fun_prop)
  have hs : (fun u => t-u) ⁻¹' Ioo 0 (t-s) = Ioo s t := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [hs] at h
  exact h.trans (Window.lintegral_power (sub_pos.mpr hst) (exponent_gt hr))

theorem drive_mass (ha : Q.Admissible) (s t : ℝ) : Q.h.measure (Ioo s t) ≤ 1 := by
  refine (measure_mono Ioo_subset_Ioc_self).trans ?_
  rw [StieltjesFunction.measure_Ioc, ENNReal.ofReal_le_one]
  exact (sub_le_self _ (Weak.drive_bounds ha s).1).trans (Weak.drive_bounds ha t).2

/-- Uniform constants for the three actions of Lemma 2 used in (9). -/
structure Bounds (K : Set Plane) (T : Evolution) (k r : ℝ) where
  A : ℝ≥0∞
  B : ℝ≥0∞
  D : ℝ≥0∞
  afin : A < ⊤
  bfin : B < ⊤
  dfin : D < ⊤
  initial : ∀ {Q : Trajectory} {E : Field}, Q.Solution K T E → Lift E →
    ∀ s ∈ Q.I, ∀ t, t-s ∈ Ioc 0 k →
    eLpNorm (T.forward Q.a Q.h t s (Q.z E s)) (ENNReal.ofReal r) (dx (exterior K Q.a)) ≤
      A * ENNReal.ofReal (decay (t-s) 4 (ENNReal.ofReal r) 0) *
        eLpNorm (Q.z E s) 4 (dx (exterior K Q.a))
  stress : ∀ {Q : Trajectory} {E : Field}, Q.Solution K T E →
    ∀ t ∈ Q.I, ∀ s, t-s ∈ Ioc 0 k → ∀ᵐ u ∂volume.restrict (Ioo s t),
    eLpNorm (T.divergence Q.a Q.h t u (Q.F u)) (ENNReal.ofReal r) (dx (exterior K Q.a)) ≤
      ENNReal.ofReal ((t-u) ^ exponent r) * (B * Q.Z K)
  projected : ∀ {Q : Trajectory} {E : Field}, Q.Solution K T E →
    ∀ s t, t-s ∈ Ioc 0 k → ∀ f : Field, MemLp f 2 volume → MemLp f (ENNReal.ofReal r) volume →
    eLpNorm (T.projected Q.a Q.h t s f) (ENNReal.ofReal r) (dx (exterior K Q.a)) ≤
      D * eLpNorm f (ENNReal.ofReal r) volume

theorem lag (hst : t-s ∈ Ioc 0 k) {u : ℝ} (hu : u ∈ Ioo s t) : t-u ∈ Ioc 0 k :=
  ⟨sub_pos.mpr hu.2, (sub_le_sub_left hu.1.le _).trans hst.2⟩

theorem bounds (hw : Window K T) (hp : Window.Helmholtz K P) (hid : Projected K T P)
    (hk : 0 < k) (hr : 4 ≤ r) : Nonempty (Bounds K T k r) := by
  have hr1 : 1 < r := by linarith
  obtain ⟨A,hA,ha⟩ := hw k hk 4 (by norm_num) (ENNReal.ofReal r) (ENNReal.ofReal_le_ofReal hr)
  obtain ⟨B,hB,hb⟩ := hw k hk 3 (by norm_num) (ENNReal.ofReal r)
    (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨D,_,hd⟩ := hw k hk r hr1 (ENNReal.ofReal r) le_rfl
  obtain ⟨L,_,hl⟩ := hp r hr1
  refine ⟨⟨ENNReal.ofReal A, ENNReal.ofReal B * 4, ENNReal.ofReal D * ENNReal.ofReal L,
    by finiteness, by finiteness, by finiteness, ?_, ?_, ?_⟩⟩
  · intro Q E hq hE s hs t hst
    have h := (ha Q.a hq.1 _ (Tested.speed hq.2.2.1) s t hst).1 (Q.z E s)
    rw [ENNReal.ofReal_ofNat] at h
    rw [← ENNReal.ofReal_mul hA.le]
    exact (h (Tested.z_memLp hE hq hs) (hq.2.2.2.2.2.1 s hs)).1
  · intro Q E hq t ht s hst
    filter_upwards [stress_ae hq ht s, ae_restrict_mem measurableSet_Ioo] with u hu hi
    have h := (hb Q.a hq.1 _ (Tested.speed hq.2.2.1) u t (lag hst hi)).2 (by norm_num) (Q.F u)
    rw [ENNReal.ofReal_ofNat] at h
    refine (h hu.1).trans ((mul_le_mul_right hu.2 _).trans_eq ?_)
    rw [ENNReal.ofReal_mul hB.le, decay, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
      ← one_div, ← mul_assoc, mul_comm (ENNReal.ofReal B)]
    unfold exponent
    ac_rfl
  · intro Q E hq s t hst f h2 hf
    obtain ⟨hm,hsol,hbnd⟩ := hl Q.a hq.1 f (hf.restrict _)
    have h := ((hd Q.a hq.1 _ (Tested.speed hq.2.2.1) s t hst).1 _ hm hsol).1
    rw [Window.decay_diagonal (by linarith), mul_one] at h
    rw [eLpNorm_congr_ae (hid Q.a hq.1 _ (Tested.speed hq.2.2.1) s t (sub_pos.mp hst.1)
      f (h2.restrict _)), mul_assoc]
    exact h.trans (mul_le_mul_right (hbnd.trans (mul_le_mul_right
      (eLpNorm_mono_measure _ Measure.restrict_le_self) _)) _)

end Finn.Smoothing
