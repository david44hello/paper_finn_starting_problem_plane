-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CurlFlowTrace
public import Finn.MildWeakPropagation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.LinearTrace

/-! Continuity in the terminal time of the tested mild identity (9).
The initial time stays fixed. Only the pairings in the actual grouping
of (9) need to be measurable in the source time. -/

variable {s t b δ : ℝ} {μ : Measure ℝ} {f : ℝ → ℝ → ℝ}

/-- Dominated convergence up to a moving cutoff. For the acceleration
we take δ = 0, so the exceptional source time is precisely t. -/
private theorem continuous_cut [NullSingletonClass μ] (hμ : μ (Ioo s b) < ⊤)
    (ht : t ∈ Ioo s b) (hδ : 0 ≤ δ) {C : ℝ≥0∞} (hC : C < ⊤)
    (hi : ∀ x ∈ Ioo s b, IntegrableOn (f x) (Ioo s x) μ)
    (hb : ∀ x ∈ Ioo s b, ∀ᵐ r ∂μ.restrict (Ioo s x), r < x - δ → ‖f x r‖ₑ ≤ C)
    (hc : ∀ᵐ r ∂μ.restrict (Ioo s b), r < t → ContinuousAt (fun x => f x r) t) :
    ContinuousAt (fun x => ∫ r in Ioo s (x - δ), f x r ∂μ) t := by
  let g := fun x => (Iio (x - δ)).indicator (f x)
  have he (x : ℝ) (hx : x ∈ Ioo s b) : Iio (x - δ) ∩ Ioo s b = Ioo s (x - δ) := by
    rw [inter_comm, Ioo_inter_Iio, min_eq_right ((sub_le_self _ hδ).trans hx.2.le)]
  have hG : ContinuousAt (fun x => ∫ r in Ioo s b, g x r ∂μ) t := by
    refine continuousAt_of_dominated (bound := fun _ => C.toReal) ?_ ?_
      (integrableOn_const hμ.ne) ?_
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      suffices Integrable (g x) (μ.restrict (Ioo s b)) from this.aestronglyMeasurable
      rw [show g x = _ from rfl, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, he x hx]
      exact (hi x hx).mono_set (Ioo_subset_Ioo_right (sub_le_self x hδ))
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      have H := (ae_restrict_iff' measurableSet_Ioo).mp (hb x hx)
      filter_upwards [ae_restrict_of_ae H, ae_restrict_mem measurableSet_Ioo] with r hr hmem
      by_cases h : r < x - δ
      · rw [show g x r = f x r from indicator_of_mem h _, ← toReal_eNorm]
        exact ENNReal.toReal_mono hC.ne (hr ⟨hmem.1,h.trans_le (sub_le_self _ hδ)⟩ h)
      · rw [show g x r = 0 from indicator_of_notMem h _, norm_zero]
        exact ENNReal.toReal_nonneg
    · filter_upwards [hc, (μ.restrict (Ioo s b)).ae_ne (t - δ)] with r hr hn
      rcases hn.lt_or_gt with h | h
      · apply (hr (h.trans_le (sub_le_self _ hδ))).congr
        filter_upwards [lt_mem_nhds (lt_sub_iff_add_lt.mp h)] with x hx
        exact (indicator_of_mem (show r ∈ Iio (x - δ) from lt_sub_iff_add_lt.mpr hx) (f x)).symm
      · apply (continuousAt_const (y := (0 : ℝ))).congr
        filter_upwards [gt_mem_nhds (sub_lt_iff_lt_add.mp h)] with x hx
        exact (indicator_of_notMem (show r ∉ Iio (x - δ) from
          (sub_lt_iff_lt_add.mpr hx).not_gt) (f x)).symm
  apply hG.congr
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  dsimp only [g]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, he x hx]

theorem drive_nullSingleton {P : Trajectory} (hp : P.Admissible) :
    NullSingletonClass P.h.measure := by
  refine ⟨fun t => ?_⟩
  have h := (FreeLift.continuous_speed hp).continuousAt (x := t)
  rw [StieltjesFunction.measure_singleton, h.continuousWithinAt.leftLim_eq, sub_self,
    ENNReal.ofReal_zero]

open Smoothing

variable {A B : ℝ≥0∞}

/-- The last δ units of ordinary time have cost O(δ^(5/12) + δ).
This bound holds for each terminal time x with the same constants. -/
private theorem tail_bound (hA : A < ⊤) (hδ : 0 < δ) {x : ℝ} (hx : s < x - δ)
    (hi : IntegrableOn (f x) (Ioo s x))
    (hb : ∀ᵐ r ∂volume.restrict (Ioo s x),
      ‖f x r‖ₑ ≤ ENNReal.ofReal ((x-r) ^ exponent 4) * A + B) :
    edist (∫ r in Ioo s x, f x r) (∫ r in Ioo s (x - δ), f x r) ≤
      gain δ 4 * A + B * ENNReal.ofReal δ := by
  have hd := sub_lt_self x hδ
  have hl : Ioc s (x-δ) ⊆ Ioo s x := fun _ h => ⟨h.1, h.2.trans_lt hd⟩
  have hr : Ioo (x-δ) x ⊆ Ioo s x := Ioo_subset_Ioo_left hx.le
  have H : Disjoint (Ioc s (x-δ)) (Ioo (x-δ) x) :=
    disjoint_left.mpr fun _ hu hv => hu.2.not_gt hv.1
  rw [← Ioc_union_Ioo_eq_Ioo hx.le hd, setIntegral_union H measurableSet_Ioo
    (hi.mono_set hl) (hi.mono_set hr), integral_Ioc_eq_integral_Ioo, eDist_eq_eNorm_sub,
    add_sub_cancel_left]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae
    (ae_mono (Measure.restrict_mono hr le_rfl) hb)).trans_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_mul_const' _ _ hA.ne,
    stress_integral le_rfl hd, setLIntegral_const, Real.volume_Ioo, sub_sub_cancel]
  rfl

private theorem tail_limit (hA : A < ⊤) (hB : B < ⊤) :
    Tendsto (fun δ => gain δ 4 * A + B * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
  have he : 0 < exponent 4 + 1 := by norm_num [exponent]
  have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hg : Tendsto (fun δ => gain δ 4) (𝓝[>] 0) (𝓝 0) := by
    have hp := (h.rpow_const (Or.inr he.le)).div_const (exponent 4 + 1)
    simpa only [gain, Real.zero_rpow he.ne', zero_div, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hp
  simpa only [ENNReal.ofReal_zero, zero_mul, mul_zero, add_zero] using
    (ENNReal.Tendsto.mul_const hg (Or.inr hA.ne)).add
      (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h) (Or.inr hB.ne))

/-- The singular kernel moves with x. Truncate before applying dominated
convergence, then recover the original integral by local uniform approximation. -/
private theorem continuous_bulk (ht : t ∈ Ioo s b) (hA : A < ⊤) (hB : B < ⊤)
    (hi : ∀ x ∈ Ioo s b, IntegrableOn (f x) (Ioo s x))
    (hb : ∀ x ∈ Ioo s b, ∀ᵐ r ∂volume.restrict (Ioo s x),
      ‖f x r‖ₑ ≤ ENNReal.ofReal ((x-r) ^ exponent 4) * A + B)
    (hc : ∀ᵐ r ∂volume.restrict (Ioo s b), r < t → ContinuousAt (fun x => f x r) t) :
    ContinuousAt (fun x => ∫ r in Ioo s x, f x r) t := by
  apply continuousAt_of_locally_uniform_approx_of_continuousAt
  intro U hU
  obtain ⟨ε,hε,hu⟩ := mem_uniformity_edist.mp hU
  obtain ⟨δ,⟨hd,hdt⟩,he⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (t-s) from
    Ioo_mem_nhdsGT (sub_pos.mpr ht.1)).and
      ((tail_limit hA hB).eventually (gt_mem_nhds hε))).exists
  have hst : s + δ < t := by linarith
  refine ⟨Ioo (s+δ) b, isOpen_Ioo.mem_nhds ⟨hst,ht.2⟩,
    fun x => ∫ r in Ioo s (x-δ), f x r, ?_, ?_⟩
  · have hC : ENNReal.ofReal (δ ^ exponent 4) * A + B < ⊤ := by finiteness
    refine continuous_cut (by rw [Real.volume_Ioo]; finiteness) ht hd.le hC hi ?_ hc
    intro x hx
    filter_upwards [hb x hx] with r hr h
    have hrd : δ ≤ x-r := by linarith
    exact hr.trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hd hrd (by norm_num [exponent]))) _) le_rfl)
  · intro x hx
    have hx' : x ∈ Ioo s b := ⟨(lt_add_of_pos_right s hd).trans hx.1,hx.2⟩
    exact hu ((tail_bound hA hd (lt_sub_iff_add_lt.mpr hx.1) (hi x hx') (hb x hx')).trans_lt he)

variable {K Ω : Set Plane} {T : Evolution} {Q : Window.Projection}
  {P : Trajectory} {E g u : Field} {U : Flow} {a : ℝ} {h : Speed}

/-- Individual data only. No dependence on the solution, the source
history, or the choice of lift. -/
structure Orbits (K : Set Plane) (T : Evolution) (C : Set Plane → ℝ → Flow → Prop) : Prop where
  forward : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
    ∀ s : ℝ, ∀ f, MemLp f 4 (dx (exterior K a)) → Solenoidal (exterior K a) f →
      C (exterior K a) s (fun t => T.forward a h t s f)
  projected : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
    ∀ s : ℝ, ∀ f, MemLp f 2 (dx (exterior K a)) →
      C (exterior K a) s (fun t => T.projected a h t s f)
  divergence : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
    ∀ s : ℝ, ∀ F, MemLp F 2 (dx (exterior K a)) →
      C (exterior K a) s (fun t => T.divergence a h t s F)

/-- Strong L⁴ continuity only at positive lag. Membership of the propagated
fields in L⁴ follows from the window estimates below. -/
def StrongOrbit (Ω : Set Plane) (s : ℝ) (U : Flow) : Prop :=
  ∀ t > s, Tendsto (fun x => eLpNorm (U x - U t) 4 (dx Ω)) (𝓝 t) (𝓝 0)

/-- Compact solenoidal tests suffice for the curl trace. -/
def TestedOrbit (Ω : Set Plane) (s : ℝ) (U : Flow) : Prop :=
  ∀ t > s, ∀ g, SmoothTest Ω g → (∀ y, divV g y = 0) →
    ContinuousAt (fun x => pairing Ω (U x) g) t

private def InFour (Ω : Set Plane) (s : ℝ) (U : Flow) : Prop :=
  ∀ t > s, MemLp (U t) 4 (dx Ω)

private theorem forward_two (hw : Window K T) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hm : MeasurableSpeed h) (hs : Solenoidal (exterior K a) u)
    (hu : MemLp u 2 (dx (exterior K a))) :
    InFour (exterior K a) s (fun t => T.forward a h t s u) := by
  intro t ht
  obtain ⟨_,_,H⟩ := hw (t-s) (sub_pos.mpr ht) 2 (by norm_num) 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at H
  exact (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
    (((H a ha h hm s t ⟨sub_pos.mpr ht,le_rfl⟩).1 u hu hs).1.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top))

private theorem inFour (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Projected K T Q) : Orbits K T InFour := by
  constructor
  · intro a ha h _ hm s f hf hd t ht
    exact (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hm ht hf hd).1
  · intro a ha h _ hm s f hf t ht
    obtain ⟨_,_,H⟩ := hq 2 (by norm_num)
    rw [ENNReal.ofReal_ofNat] at H
    obtain ⟨hv,hd,_⟩ := H a ha f hf
    exact (forward_two hw ha hm hd hv t ht).ae_eq (hid a ha h hm s t ht f hf).symm
  · intro a ha h _ hm s F hf t ht
    obtain ⟨_,_,H⟩ := hw (t-s) (sub_pos.mpr ht) 2 (by norm_num) 4 (by norm_num)
    rw [ENNReal.ofReal_ofNat] at H
    exact (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      (((H a ha h hm s t ⟨sub_pos.mpr ht,le_rfl⟩).2 le_rfl F hf).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Window.matrix_memLp hf).eLpNorm_lt_top))

private theorem test_mem (hg : SmoothTest Ω g) : MemLp g (4/3) (dx Ω) :=
  (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _

private theorem test_bound (hu : MemLp u 4 (dx Ω)) (hg : SmoothTest Ω g) :
    ‖pairing Ω u g‖ₑ ≤ eLpNorm u 4 (dx Ω) * eLpNorm g (4/3) (dx Ω) := by
  have hq : ENNReal.ofReal (4/3 : ℝ) = 4/3 := by norm_num [ENNReal.ofReal_div_of_pos]
  have hc : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
  have H := Window.pairing_le (Ω := Ω) (f := u) (g := g) hc
    (by simpa using hu) (by rw [hq]; exact (test_mem hg).eLpNorm_lt_top)
  rwa [ENNReal.ofReal_ofNat,hq] at H

private theorem tested_of_strong (hu : InFour Ω s U) (hs : StrongOrbit Ω s U) :
    TestedOrbit Ω s U := by
  intro t ht g hg _
  have h := ENNReal.Tendsto.mul_const (hs t ht) (Or.inr (test_mem hg).eLpNorm_lt_top.ne)
  rw [zero_mul] at h
  apply tendsto_iff_edist_tendsto_0.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [lt_mem_nhds ht] with x hx
  have := Tested.conjugate
  have he : pairing Ω (U x - U t) g = pairing Ω (U x) g - pairing Ω (U t) g := by
    simp only [pairing, Pi.sub_apply, inner_sub_left]
    exact integral_sub (Tested.integrable_inner (hu x hx) (test_mem hg))
      (Tested.integrable_inner (hu t ht) (test_mem hg))
  rw [eDist_eq_eNorm_sub, ← he]
  exact test_bound ((hu x hx).sub (hu t ht)) hg

theorem testedOrbits_of_strong (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Projected K T Q) (hl : Orbits K T StrongOrbit) :
    Orbits K T TestedOrbit := by
  have H := inFour hw hq hid
  exact ⟨fun a ha h hc hm s f hf hd => tested_of_strong (H.forward a ha h hc hm s f hf hd)
      (hl.forward a ha h hc hm s f hf hd),
    fun a ha h hc hm s f hf => tested_of_strong (H.projected a ha h hc hm s f hf)
      (hl.projected a ha h hc hm s f hf),
    fun a ha h hc hm s F hf => tested_of_strong (H.divergence a ha h hc hm s F hf)
      (hl.divergence a ha h hc hm s F hf)⟩

/-- After a restart only continuity of the ordinary forward solution is needed. -/
private theorem restart {r : ℝ} (hr : r < t) (hg : SmoothTest Ω g) (hd : ∀ y, divV g y = 0)
    {V : Flow} (hv : TestedOrbit Ω r V) (he : ∀ x > r, U x =ᵐ[dx Ω] V x) :
    ContinuousAt (fun x => pairing Ω (U x) g) t := by
  apply (hv t hr g hg hd).congr
  filter_upwards [lt_mem_nhds hr] with x hx
  exact integral_congr_ae ((he x hx).symm.mono fun y hy =>
    congrArg (fun v => inner ℝ v (g y)) hy)

/-- Composition at an intermediate time reduces all three continuity
requirements to the forward map on solenoidal L⁴ data. -/
theorem testedOrbits_of_forward (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Projected K T Q) (hc : Window.Composition K T)
    (hfwd : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
      ∀ s : ℝ, ∀ f, MemLp f 4 (dx (exterior K a)) → Solenoidal (exterior K a) f →
        TestedOrbit (exterior K a) s (fun t => T.forward a h t s f)) :
    Orbits K T TestedOrbit := by
  refine ⟨hfwd, ?_, ?_⟩
  · intro a ha h hh hm s f hf t ht g hg hd
    obtain ⟨r,hsr,hrt⟩ := exists_between ht
    obtain ⟨_,_,H⟩ := hq 2 (by norm_num)
    rw [ENNReal.ofReal_ofNat] at H
    obtain ⟨hv,hs,_⟩ := H a ha f hf
    have hp := hc.1 false 2 (by norm_num) a ha h hm s r hsr (Q a f) ⟨by simpa using hv,hs⟩
    have h4 := forward_two hw ha hm hs hv r hsr
    exact restart hrt hg hd (hfwd a ha h hh hm r _ h4 hp.2.1)
      (fun x hx => (hid a ha h hm s x (hsr.trans hx) f hf).trans (hp.2.2 x hx))
  · intro a ha h hh hm s F hf t ht g hg hd
    obtain ⟨r,hsr,hrt⟩ := exists_between ht
    have hp := hc.2 2 le_rfl a ha h hm s r hsr F (by
      change MemLp F (ENNReal.ofReal 2) _
      simpa using hf)
    have h4 := (inFour hw hq hid).divergence a ha h hh hm s F hf r hsr
    exact restart hrt hg hd (hfwd a ha h hh hm r _ h4 hp.2.1) hp.2.2

/-- In particular the spatial input to the momentum law already suffices.
Only the interior differential equation in its forward field is used. -/
theorem testedOrbits_of_spatial (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Projected K T Q) (hc : Window.Composition K T) (hl : MildWeak.SpatialLaws K T) :
    Orbits K T TestedOrbit := by
  apply testedOrbits_of_forward hw hq hid hc
  intro a ha h hh hm s f hf hs t ht g hg hd
  exact ((hl.forward a ha h hh hm s f hf hs).1 t ht g hg hd).continuousAt

open MildWeak (bulk impulse initial)

private theorem test_bound_of_le {C : ℝ≥0∞} (hC : C < ⊤)
    (hu : eLpNorm u 4 (dx Ω) ≤ C) (hg : SmoothTest Ω g) :
    ‖pairing Ω u g‖ₑ ≤ C * eLpNorm g (4/3) (dx Ω) :=
  (test_bound ((memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (hu.trans_lt hC)) hg).trans
    (mul_le_mul_left hu _)

private theorem time_window {x : ℝ} (hx : x ∈ Ioo s b) : x-s ∈ Ioc 0 (b-s) :=
  ⟨sub_pos.mpr hx.1, sub_le_sub_right hx.2.le s⟩

/-- Split the spatial integral at a good source time. The time integrals
continue to use the grouped measurable bulk term from the solution. -/
private theorem bulk_orbit (hm : Orbits K T InFour) (hl : Orbits K T TestedOrbit)
    (hE : Lift E) (hp : P.Solution K T E) (hb : b ∈ P.I)
    (hg : SmoothTest (exterior K P.a) g) (hd : ∀ y, divV g y = 0) :
    ∀ᵐ r ∂volume.restrict (Ioo s b), r < t →
      ContinuousAt (fun x => pairing (exterior K P.a) (bulk T E P x r) g) t := by
  have hc := FreeLift.continuous_speed hp.2.2.1
  have hh := Tested.speed hp.2.2.1
  filter_upwards [Tested.stress_memLp_ae hp hb s] with r hf hrt
  have hu : MemLp (Weak.source P E r) 2 (dx (exterior K P.a)) :=
    (Tested.source_memLp hE P r).restrict _
  have h₁ := hl.divergence P.a hp.1 P.h hc hh r _ hf t hrt g hg hd
  have h₂ := hl.projected P.a hp.1 P.h hc hh r _ hu t hrt g hg hd
  apply (h₁.add h₂).congr
  filter_upwards [lt_mem_nhds hrt] with x hx
  have := Tested.conjugate
  exact (Tested.pairing_add
    (Tested.integrable_inner (hm.divergence P.a hp.1 P.h hc hh r _ hf x hx) (test_mem hg))
    (Tested.integrable_inner (hm.projected P.a hp.1 P.h hc hh r _ hu x hx) (test_mem hg))).symm

private theorem bulk_continuous (M : Bounds K T (b-s) 4)
    (hm : Orbits K T InFour) (hl : Orbits K T TestedOrbit)
    (hE : Lift E) (hp : P.Solution K T E) (hb : b ∈ P.I) (ht : t ∈ Ioo s b)
    (hg : SmoothTest (exterior K P.a) g) (hd : ∀ y, divV g y = 0)
    (hi : ∀ x ∈ Ioo s b, IntegrableOn
      (fun r => pairing (exterior K P.a) (bulk T E P x r) g) (Ioo s x)) :
    ContinuousAt (fun x => ∫ r in Ioo s x, pairing (exterior K P.a) (bulk T E P x r) g) t := by
  let D := eLpNorm g (4/3) (dx (exterior K P.a))
  let A := M.B * P.Z K
  let B := M.D * (derivatives E 4 * ENNReal.ofReal P.lam)
  have hD : D < ⊤ := (test_mem hg).eLpNorm_lt_top
  have hA : A < ⊤ := ENNReal.mul_lt_top M.bfin hp.2.2.2.2.2.2.2.1
  have hB : B < ⊤ := ENNReal.mul_lt_top M.dfin (ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨(Tested.dx_memLp hE).eLpNorm_lt_top,
      (Tested.lap_memLp hE).eLpNorm_lt_top⟩) ENNReal.ofReal_lt_top)
  refine continuous_bulk ht (ENNReal.mul_lt_top hA hD) (ENNReal.mul_lt_top hB hD)
    hi ?_ (bulk_orbit hm hl hE hp hb hg hd)
  intro x hx
  have hs := M.stress hp x (Tested.earlier hp.2.2.1 hb hx.2) s (time_window hx)
  rw [ENNReal.ofReal_ofNat] at hs
  filter_upwards [hs, ae_restrict_mem measurableSet_Ioo] with r hr hrx
  have hu := M.projected hp r x (lag (time_window hx) hrx) _ (Tested.source_memLp hE P r)
    (Tested.source_memLp hE P r)
  rw [ENNReal.ofReal_ofNat] at hu
  have hv := hu.trans (mul_le_mul_right (source_le hp (by norm_num) r) _)
  have hfin : ENNReal.ofReal ((x-r) ^ exponent 4) * A + B < ⊤ := by finiteness
  refine (test_bound_of_le hfin ((eLpNorm_add_le (by norm_num)).trans
    (add_le_add hr hv)) hg).trans_eq ?_
  rw [add_mul, mul_assoc]

/-- The impulse uses the diagonal L⁴ estimate, with no power singularity.
The mass bound and null singleton property both concern dh itself. -/
private theorem impulse_continuous (M : Bounds K T (b-s) 4) (hl : Orbits K T TestedOrbit)
    (hE : Lift E) (hp : P.Solution K T E) (ht : t ∈ Ioo s b)
    (hg : SmoothTest (exterior K P.a) g) (hd : ∀ y, divV g y = 0)
    (hi : ∀ x ∈ Ioo s b, IntegrableOn
      (fun r => pairing (exterior K P.a) (impulse T E P x r) g) (Ioo s x) P.h.measure) :
    ContinuousAt (fun x => ∫ r in Ioo s x,
      pairing (exterior K P.a) (impulse T E P x r) g ∂P.h.measure) t := by
  have := drive_nullSingleton hp.2.2.1
  have hmass := (drive_mass hp.2.2.1 s b).trans_lt ENNReal.one_lt_top
  have h₂ : MemLp (P.lam • E) 2 volume := (Tested.lift_memLp hE).const_smul _
  have h₄ : MemLp (P.lam • E) 4 volume := (Tested.lift_memLp hE).const_smul _
  have hC := ENNReal.mul_lt_top M.dfin h₄.eLpNorm_lt_top
  have hD := ENNReal.mul_lt_top hC (test_mem hg).eLpNorm_lt_top
  suffices ContinuousAt (fun x => ∫ r in Ioo s (x - 0),
      pairing (exterior K P.a) (impulse T E P x r) g ∂P.h.measure) t by simpa using this
  refine continuous_cut hmass ht le_rfl hD hi ?_ ?_
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr _
    have hu := M.projected hp r x (lag (time_window hx) hr) _ h₂
    rw [ENNReal.ofReal_ofNat] at hu
    exact test_bound_of_le hC (hu h₄) hg
  · exact ae_of_all _ fun r hr => hl.projected P.a hp.1 P.h
      (FreeLift.continuous_speed hp.2.2.1) (Tested.speed hp.2.2.1) r _ (h₂.restrict _) t hr g hg hd

/-- Use a single earlier time s throughout a neighborhood of t, for
both measures in (9) and for the homogeneous term. -/
theorem lifted_pairing (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Projected K T Q) (hl : Orbits K T TestedOrbit)
    (hE : Lift E) (hp : P.Solution K T E) (hb : b ∈ P.I) (ht : t ∈ Ioo s b)
    (hg : SmoothTest (exterior K P.a) g) (hd : ∀ y, divV g y = 0) :
    ContinuousAt (fun x => pairing (exterior K P.a) (P.z E x) g) t := by
  let Ω := exterior K P.a
  have hsb := ht.1.trans ht.2
  have hs := Tested.earlier hp.2.2.1 hb hsb
  have H (x : ℝ) (hx : x ∈ Ioo s b) :
      IntegrableOn (fun r => pairing Ω (bulk T E P x r) g) (Ioo s x) ∧
      IntegrableOn (fun r => pairing Ω (impulse T E P x r) g) (Ioo s x) P.h.measure ∧
      pairing Ω (P.z E x) g = pairing Ω (initial T E P s x) g +
        (∫ r in Ioo s x, pairing Ω (bulk T E P x r) g) +
        ∫ r in Ioo s x, pairing Ω (impulse T E P x r) g ∂P.h.measure :=
    hp.2.2.2.2.2.2.2.2 s hs x (Tested.earlier hp.2.2.1 hb hx.2) hx.1 g hg
  obtain ⟨M⟩ := bounds hw hq hid (sub_pos.mpr hsb) (le_refl 4)
  have h₀ := hl.forward P.a hp.1 P.h (FreeLift.continuous_speed hp.2.2.1)
    (Tested.speed hp.2.2.1) s _ (Tested.z_memLp hE hp hs) (hp.2.2.2.2.2.1 s hs) t ht.1 g hg hd
  have h₁ := bulk_continuous M (inFour hw hq hid) hl hE hp hb ht hg hd (fun x hx => (H x hx).1)
  have h₂ := impulse_continuous M hl hE hp ht hg hd (fun x hx => (H x hx).2.1)
  apply ((h₀.add h₁).add h₂).congr
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact (H x hx).2.2.symm

/-- The operator input is only continuity of pairings at positive lag.
The drive may have a singular continuous acceleration measure. -/
theorem weakTrace_of_orbits (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hq : Window.Helmholtz K Q) (hid : Projected K T Q)
    (hl : Orbits K T TestedOrbit) (hp : P.Solution K T E) :
    CurlFlow.weakTrace (exterior K P.a) P.I P.v := by
  apply CurlFlow.weakTrace_of_lifted hK hE hp
  intro g hg hd t ht
  have hright : ∃ b ∈ P.I, t < b := by
    rcases hp.2.2.1.1 with h | ⟨u,h⟩
    · exact ⟨t+1, h.symm ▸ mem_univ _, lt_add_one t⟩
    · rw [h] at ht ⊢
      obtain ⟨b,htb,hbu⟩ := exists_between (show t < u from ht)
      exact ⟨b,hbu,htb⟩
  obtain ⟨b,hb,htb⟩ := hright
  exact (lifted_pairing hw hq hid hl hE hp hb
    (show t ∈ Ioo (t-1) b from ⟨sub_lt_self _ one_pos,htb⟩) hg hd).continuousWithinAt

/-- Lemma 5 time trace from classical strong continuity for individual
input data. No composition or differential equation is needed here. -/
theorem weakTrace (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hq : Window.Helmholtz K Q) (hid : Projected K T Q)
    (hl : Orbits K T StrongOrbit) (hp : P.Solution K T E) :
    CurlFlow.weakTrace (exterior K P.a) P.I P.v :=
  weakTrace_of_orbits hK hE hw hq hid (testedOrbits_of_strong hw hq hid hl) hp

/-- With the inputs of MildWeak.momentumLaw_of_spatial, the trace needs
no additional continuity assumption on the operators or on the trajectory. -/
theorem weakTrace_of_spatial (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hq : Window.Helmholtz K Q) (hid : Projected K T Q)
    (hc : Window.Composition K T) (hl : MildWeak.SpatialLaws K T) (hp : P.Solution K T E) :
    CurlFlow.weakTrace (exterior K P.a) P.I P.v :=
  weakTrace_of_orbits hK hE hw hq hid (testedOrbits_of_spatial hw hq hid hc hl) hp

/-- The quantified form for the trace input of WholeLinear.finiteLaw.
Use the projection laws already supplied for testing the evolution. -/
theorem trace (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hq : Window.Helmholtz K Q) (hproj : Tested.ProjectionLaws K T Q)
    (hc : Window.Composition K T) (hl : MildWeak.SpatialLaws K T) :
    ∀ P : Trajectory, P.Solution K T E → CurlFlow.weakTrace (exterior K P.a) P.I P.v :=
  fun _ hp => weakTrace_of_spatial hK hE hw hq (Smoothing.projected_of_laws hproj) hc hl hp

end Finn.LinearTrace
