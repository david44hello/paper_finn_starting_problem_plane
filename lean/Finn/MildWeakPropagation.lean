-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakMoving

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! The projected and divergence orbits restart at any positive lag as
forward solutions with solenoidal L⁴ data. Hence only the forward map
needs an equation in the interior. -/

variable {K Ω : Set Plane} {T : Evolution} {Q : Window.Projection}
  {a s b : ℝ} {h : Speed} {f : Field} {F : Force} {U : Flow}

/-- Fixed spatial inputs. Initial traces only concern smooth compactly
supported solenoidal tests. The forward equation uses the same tests. -/
structure SpatialLaws (K : Set Plane) (T : Evolution) : Prop where
  forward : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
    ∀ s : ℝ, ∀ f, MemLp f 4 (dx (exterior K a)) → Solenoidal (exterior K a) f →
    let Ω := exterior K a
    let U := fun t => T.forward a h t s f
    Equation Ω h s U ∧ Trace Ω s U (pairing Ω f)
  projected : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
    ∀ s : ℝ, ∀ f, MemLp f 2 (dx (exterior K a)) →
    Trace (exterior K a) s (fun t => T.projected a h t s f) (pairing (exterior K a) f)
  divergence : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
    ∀ s : ℝ, ∀ F, MemLp F 2 (dx (exterior K a)) →
    Trace (exterior K a) s (fun t => T.divergence a h t s F)
      (fun g => -stress (exterior K a) F g)

private theorem lag_of_estimate {q d C : ℝ} (hC : 0 < C) {B : ℝ≥0∞} (hB : B < ⊤)
    (he : -1 < -(d + 1/q - (4⁻¹ : ℝ≥0∞).toReal))
    (hU : ∀ t ∈ Ioo s b, eLpNorm (U t) 4 (dx Ω) ≤
      ENNReal.ofReal (C * decay (t-s) q 4 d) * B) : Nonempty (Lag Ω s b U) := by
  refine ⟨⟨_,he, ENNReal.ofReal C * B, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB,
    fun t ht => (hU t ht).trans_eq ?_⟩⟩
  rw [ENNReal.ofReal_mul hC.le, decay, mul_assoc, mul_left_comm]

private theorem delta {t : ℝ} (ht : t ∈ Ioo s b) : t-s ∈ Ioc 0 (b-s) :=
  ⟨sub_pos.mpr ht.1,sub_le_sub_right ht.2.le s⟩

private theorem lag_forward (hw : Window K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hm : MeasurableSpeed h) (hsb : s < b) (hf : MemLp f 4 (dx (exterior K a)))
    (hd : Solenoidal (exterior K a) f) :
    Nonempty (Lag (exterior K a) s b (fun t => T.forward a h t s f)) := by
  obtain ⟨C,hC,H⟩ := hw (b-s) (sub_pos.mpr hsb) 4 (by norm_num) 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at H
  exact lag_of_estimate (d := 0) (q := 4) hC hf.eLpNorm_lt_top (by norm_num)
    (fun t ht => ((H a ha h hm s t (delta ht)).1 f hf hd).1)

private theorem lag_two (hw : Window K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hm : MeasurableSpeed h) (hsb : s < b) (hf : MemLp f 2 (dx (exterior K a)))
    (hd : Solenoidal (exterior K a) f) :
    Nonempty (Lag (exterior K a) s b (fun t => T.forward a h t s f)) := by
  obtain ⟨C,hC,H⟩ := hw (b-s) (sub_pos.mpr hsb) 2 (by norm_num) 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at H
  exact lag_of_estimate (d := 0) (q := 2) hC hf.eLpNorm_lt_top (by norm_num)
    (fun t ht => ((H a ha h hm s t (delta ht)).1 f hf hd).1)

private theorem lag_divergence (hw : Window K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hm : MeasurableSpeed h) (hsb : s < b) (hf : MemLp F 2 (dx (exterior K a))) :
    Nonempty (Lag (exterior K a) s b (fun t => T.divergence a h t s F)) := by
  obtain ⟨C,hC,H⟩ := hw (b-s) (sub_pos.mpr hsb) 2 (by norm_num) 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at H
  exact lag_of_estimate (d := 1/2) (q := 2) hC (Window.matrix_memLp hf).eLpNorm_lt_top
    (by norm_num) (fun t ht => (H a ha h hm s t (delta ht)).2 le_rfl F hf)

private theorem pairing_congr {g : Field} (he : f =ᵐ[dx Ω] g) (v : Field) :
    pairing Ω f v = pairing Ω g v :=
  integral_congr_ae (he.mono fun y hy => congrArg (fun z => inner ℝ z (v y)) hy)

private theorem equation_restart (hl : SpatialLaws K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : Continuous h) (hm : MeasurableSpeed h)
    (hr : ∀ r > s, ∃ v : Field, MemLp v 4 (dx (exterior K a)) ∧ Solenoidal (exterior K a) v ∧
      ∀ t > r, U t =ᵐ[dx (exterior K a)] T.forward a h t r v) :
    Equation (exterior K a) h s U := by
  intro t ht g hg hd
  obtain ⟨r,hsr,hrt⟩ := exists_between ht
  obtain ⟨v,hv,hsol,he⟩ := hr r hsr
  have H := (hl.forward a ha h hh hm r v hv hsol).1 t hrt g hg hd
  rw [pairing_congr (he t hrt), pairing_congr (he t hrt)]
  exact H.congr_of_eventuallyEq ((lt_mem_nhds hrt).mono fun u hu => pairing_congr (he u hu) g)

theorem SpatialLaws.laws (hl : SpatialLaws K T) (hw : Window K T)
    (hq : Window.Helmholtz K Q) (hid : Smoothing.Projected K T Q)
    (hc : Window.Composition K T) : Laws K T := by
  constructor
  · intro a ha h hh hm s b hsb φ hφ f hf hd
    obtain ⟨w⟩ := lag_forward hw ha hm hsb hf hd
    obtain ⟨hu,ht⟩ := hl.forward a ha h hh hm s f hf hd
    exact response w hsb hh hu ht hφ
  · intro a ha h hh hm s b hsb φ hφ f hf
    obtain ⟨_,_,hQ⟩ := hq 2 (by norm_num)
    rw [ENNReal.ofReal_ofNat] at hQ
    obtain ⟨hv,hd,_⟩ := hQ a ha f hf
    have he (t : ℝ) (ht : s < t) := hid a ha h hm s t ht f hf
    obtain ⟨w⟩ := lag_two hw ha hm hsb hv hd
    let w' : Lag (exterior K a) s b (fun t => T.projected a h t s f) :=
      ⟨w.e,w.above,w.C,w.finite,fun t ht =>
        (eLpNorm_congr_ae (he t ht.1)).le.trans (w.bound t ht)⟩
    refine response w' hsb hh (equation_restart hl ha hh hm ?_)
      (hl.projected a ha h hh hm s f hf) hφ
    intro r hr
    obtain ⟨w''⟩ := lag_two hw ha hm (hr.trans (lt_add_one r)) hv hd
    have hp := hc.1 false 2 (by norm_num) a ha h hm s r hr (Q a f) ⟨by simpa using hv,hd⟩
    exact ⟨_, w''.mem ⟨hr,lt_add_one r⟩, hp.2.1, fun t ht =>
      (he t (hr.trans ht)).trans (hp.2.2 t ht)⟩
  · intro a ha h hh hm s b hsb φ hφ F hf
    obtain ⟨w⟩ := lag_divergence hw ha hm hsb hf
    have hu : Equation (exterior K a) h s (fun t => T.divergence a h t s F) := by
      apply equation_restart hl ha hh hm
      intro r hr
      obtain ⟨w'⟩ := lag_divergence hw ha hm (hr.trans (lt_add_one r)) hf
      have hp := hc.2 2 le_rfl a ha h hm s r hr F (by
        change MemLp F (ENNReal.ofReal 2) _
        simpa using hf)
      exact ⟨_, w'.mem ⟨hr,lt_add_one r⟩, hp.2⟩
    simpa only [neg_neg] using
      response w hsb hh hu (hl.divergence a ha h hh hm s F hf) hφ

end Finn.MildWeak
