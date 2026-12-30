-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Tested

open Finn.Weak

/-! Linear evolution facts at strictly positive lags. For fixed terminal
test g we use forward duality on solenoidal L⁴ data, and projected duality
on arbitrary L² data. The latter follows by applying the adjoint direction
of `Window.Duality` on the reflected clock. -/

variable {K : Set Plane} {T : Evolution} {a s t k : ℝ}
  {h : Speed} {f g : Field} {p : ℝ≥0∞} {Q : Window.Projection}

structure Duality (K : Set Plane) (T : Evolution) : Prop where
  forward : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    ∀ g : Field, SmoothTest (exterior K a) g → (∀ y, divV g y = 0) →
    ∀ f : Field, MemLp f 4 (dx (exterior K a)) → Solenoidal (exterior K a) f →
      pairing (exterior K a) (T.forward a h t s f) g =
        pairing (exterior K a) f (T.adjoint a h t s g)
  projected : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    ∀ g : Field, SmoothTest (exterior K a) g → (∀ y, divV g y = 0) →
    ∀ f : Field, MemLp f 2 (dx (exterior K a)) →
      MemLp (T.projected a h t s f) 2 (dx (exterior K a)) ∧
      pairing (exterior K a) (T.projected a h t s f) g =
        pairing (exterior K a) f (T.adjoint a h t s g)

/-- Compatibility of representatives with the Helmholtz projection.
Projection fixes a solenoidal test as input to the adjoint, and projected
evolution is forward evolution of the projected datum. -/
def ProjectionLaws (K : Set Plane) (T : Evolution) (Q : Window.Projection) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    let Ω := exterior K a
    (∀ g : Field, SmoothTest Ω g → (∀ y, divV g y = 0) →
      T.adjoint a h t s (Q a g) =ᵐ[dx Ω] T.adjoint a h t s g) ∧
    (∀ f : Field, MemLp f 2 (dx Ω) →
      T.projected a h t s f =ᵐ[dx Ω] T.forward a h t s (Q a f))

theorem velocity_bound (hw : Window K T) (hk : 0 < k) (hp : 1 < p.toReal)
    (hfin : p ≠ ⊤) (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : MemLp f p (dx (exterior K a))) (hs : Solenoidal (exterior K a) f) (t : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s, t - s ∈ Ioc 0 k →
      eLpNorm (T.forward a h t s f) p (dx (exterior K a)) ≤ C ∧
      eLpNorm (T.adjoint a h t s f) p (dx (exterior K a)) ≤ C := by
  have he := ENNReal.ofReal_toReal hfin
  obtain ⟨C, _, hC⟩ := hw k hk p.toReal hp p he.le
  refine ⟨ENNReal.ofReal C * eLpNorm f p (dx (exterior K a)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top, fun s hst => ?_⟩
  have hb := (hC a ha h hh s t hst).1 f
  rw [he] at hb
  simpa [decay, one_div] using hb hf hs

theorem velocity_mem (hw : Window K T) (hp : 1 < p.toReal) (hfin : p ≠ ⊤)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h) (hst : s < t)
    (hf : MemLp f p (dx (exterior K a))) (hs : Solenoidal (exterior K a) f) :
    MemLp (T.forward a h t s f) p (dx (exterior K a)) ∧
    MemLp (T.adjoint a h t s f) p (dx (exterior K a)) := by
  have hpos := sub_pos.mpr hst
  obtain ⟨C, hc, hC⟩ := velocity_bound hw hpos hp hfin ha hh hf hs t
  have hne : p ≠ 0 := by rintro rfl; norm_num at hp
  rw [memLp_iff_eLpNorm_of_ne_zero hne, memLp_iff_eLpNorm_of_ne_zero hne]
  have hb := hC s ⟨hpos, le_rfl⟩
  exact ⟨hb.1.trans_lt hc, hb.2.trans_lt hc⟩

theorem divergence_mem (hw : Window K T) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) {F : Force}
    (hF : MemLp F 2 (dx (exterior K a))) :
    MemLp (T.divergence a h t s F) 2 (dx (exterior K a)) := by
  have hpos := sub_pos.mpr hst
  obtain ⟨C, _, hC⟩ := hw (t-s) hpos 2 (by norm_num) 2 (by norm_num)
  have hb := (hC a ha h hh s t ⟨hpos, le_rfl⟩).2 le_rfl F
  rw [ENNReal.ofReal_ofNat] at hb
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  exact (hb hF).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Window.matrix_memLp hF).eLpNorm_lt_top)

theorem adjoint_mem (hK : Body K) (hw : Window K T) (hp : 1 < p.toReal) (hfin : p ≠ ⊤)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h) (hk : 0 < k)
    (hg : SmoothTest (exterior K a) g) (hd : ∀ y, divV g y = 0) (t : ℝ) :
    MemLp (adjointExt K T a h t k g) p volume := by
  have hm : MemLp g p volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  rw [adjointExt, memLp_indicator_iff_restrict (measurable_exterior hK a).nullMeasurableSet]
  exact (velocity_mem hw hp hfin ha hh (sub_lt_self t hk) (hm.restrict _)
    (Geometry.datum_of_smoothTest hg hd).2).2

private theorem pairing_comm (Ω : Set Plane) (f g : Field) :
    pairing Ω f g = pairing Ω g f :=
  integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

theorem duality_of_window (hw : Window K T) (hQ : Window.Helmholtz K Q)
    (hd : Window.Duality K T Q) (hc : ProjectionLaws K T Q) : Duality K T := by
  constructor
  · intro a ha h hh s t hst g hg hgdiv f hf hsol
    have hm : MemLp g (4/3) (dx (exterior K a)) :=
      (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
    have hmg : MemLp g (ENNReal.ofReal (Real.conjExponent 4)) (dx (exterior K a)) := by
      rw [show ENNReal.ofReal (Real.conjExponent 4) = 4/3 by
        norm_num [Real.conjExponent, ENNReal.ofReal_div_of_pos]]
      exact hm
    have hv := (velocity_mem hw (by norm_num) (by finiteness) ha hh hst hf hsol).1
    have := conjugate
    have he := (hd a ha h hh s t hst 4 (by norm_num) 4 le_rfl g hmg).1 false f
      ⟨by simpa using hf, hsol⟩ (integrable_inner hv hm)
    simp only [Window.flow, Bool.not_false, Bool.false_eq_true, ↓reduceIte, neg_neg] at he
    rw [he]
    apply integral_congr_ae
    filter_upwards [(hc a ha h hh s t hst).1 g hg hgdiv] with y hy
    rw [hy]
  · intro a ha h hh s t hst g hg hgdiv f hf
    obtain ⟨D, _, hD⟩ := hQ 2 (by norm_num)
    rw [ENNReal.ofReal_ofNat] at hD
    obtain ⟨hm, hs, _⟩ := hD a ha f hf
    have hp := (hc a ha h hh s t hst).2 f hf
    have hv := (velocity_mem hw (by norm_num) (by finiteness) ha hh hst hm hs).1
    refine ⟨hv.ae_eq hp.symm, ?_⟩
    have htest := Geometry.datum_of_smoothTest hg hgdiv
    have hadj := (velocity_mem hw (by norm_num) (by finiteness) ha hh hst htest.1 htest.2).2
    have hmf : MemLp f (ENNReal.ofReal (Real.conjExponent 2)) (dx (exterior K a)) := by
      norm_num [Real.conjExponent]
      exact hf
    have he := (hd a ha h hh (-t) (-s) (neg_lt_neg hst) 2 le_rfl 2 le_rfl f hmf).1 true g
    simp only [Window.velocity, Window.flow, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      neg_neg, ENNReal.ofReal_ofNat] at he
    rw [pairing_comm _ f, he htest (integrable_inner hadj hf), pairing_comm _ g]
    apply integral_congr_ae
    filter_upwards [hp] with y hy
    rw [hy]

end Finn.Tested
