-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelForwardScale

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.DuhamelForward

/-! The forward part of MildWeak.SpatialLaws. Work first in elapsed time,
so the high-exponent Volterra identity is tested at the actual source
time r. Only the last step translates back to physical time. -/

variable {K : Set Plane} {T : Evolution} {P : Window.Projection}
  {a s t : ℝ} {h : Speed} {f g : Field}

private theorem window (hK : Body K) (op : WindowInputs K T P) : Window K T :=
  Window.window_of_stokes (op.stokes hK) (op.helmholtz hK) (op.compose hK) (op.dual hK)
    (VolterraBridge.weighted hK (op.stokes hK) (op.helmholtz hK)
      op.stokes_low (op.interior hK) op.low)
    (VolterraTop.formulas hK (op.stokes hK) (op.helmholtz hK) op.stokes_low (op.interior hK)
      op.low (op.stokes_high hK) op.high)

private def orbit (T : Evolution) (a : ℝ) (h : Speed) (s : ℝ) (f : Field) : Flow :=
  fun r => T.forward a h (s+r) s f

private def term (K : Set Plane) (T : Evolution) (a : ℝ) (h : Speed) (s : ℝ)
    (f g : Field) (t r : ℝ) : ℝ :=
  -h (s+r) * pairing (exterior K a) (impulse T a r (orbit T a h s f r) t) g

private theorem reflected {F : ℝ → ℝ} (ht : 0 < t)
    (hi : IntegrableOn (fun u => F (t-u)) (Ioo 0 t)) :
    IntegrableOn F (Ioo 0 t) ∧ (∫ u in Ioo 0 t, F (t-u)) = ∫ r in Ioo 0 t, F r := by
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hi ⊢
    simpa only [sub_zero, sub_self, sub_sub_cancel] using (hi.comp_sub_left t).symm
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_sub_left F, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]

/-- The L⁴ identity and time integrability of the velocity observation
come from the very same strongly measurable Volterra solution. -/
private theorem formula (hK : Body K) (op : WindowInputs K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hm : MeasurableSpeed h) (s : ℝ)
    (hf : MemLp f 4 (dx (exterior K a))) (hs : Solenoidal (exterior K a) f)
    (hg : SmoothTest (exterior K a) g) (t : ℝ) (ht : 0 < t) :
    let Ω := exterior K a
    let U := orbit T a h s f
    IntegrableOn (fun r => h (s+r) * pairing Ω (U r) g) (Ioo 0 t) ∧
    IntegrableOn (term K T a h s f g t) (Ioo 0 t) ∧
    pairing Ω (U t) g = pairing Ω (T.forward a 0 t 0 f) g +
      ∫ r in Ioo 0 t, term K T a h s f g t r := by
  intro Ω U
  let := VolterraTop.exponent_fact (by norm_num : (1:ℝ) < 4)
  let D := (op.stokes_high hK).inputs (op.stokes hK) (op.helmholtz hK) ha
    (by norm_num : (2:ℝ) < 4)
  let d := fun r => Window.signedSpeed false h (s+r)
  have hd : VolterraTop.Drift d := VolterraTop.signed_drift hm false s
  have hgood : VolterraTop.Good Ω 4 f := ⟨by simpa using hf,hs⟩
  have hv := (D.solution_spec hd hgood).1
  have he (r : ℝ) (hr : 0 < r) : ⇑(D.solution d f r) =ᵐ[dx Ω] U r :=
    (op.high a 4 D false h hm s r hr f hgood).symm
  have hg' := test_mem hg (ENNReal.ofReal (Real.conjExponent 4))
  obtain ⟨hi,heq⟩ := D.test_lag hgood hv he ht hg'
  obtain ⟨hi',he'⟩ := reflected (F := term K T a h s f g t) ht hi
  refine ⟨?_, hi', heq.trans (congrArg (_ + ·) he')⟩
  have hq : (1:ℝ) < 4 := by norm_num
  have hy : IntegrableOn (fun r => pairing Ω (U r) g) (Ioo 0 t) := by
    refine ((VolterraTop.observe hq hg').integrable_comp (D.time_integrable hd hgood hv ht)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact VolterraTop.observe_ae hq hg' (he r hr.1)
  refine Integrable.bdd_mul hy (hm.1.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun r => ?_)
  exact (Real.norm_of_nonneg (hm.2 (s+r)).1).trans_le (hm.2 _).2

private theorem term_bound (hK : Body K) (op : WindowInputs K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hm : MeasurableSpeed h) (s : ℝ)
    (hf : MemLp f 4 (dx (exterior K a))) (hs : Solenoidal (exterior K a) f)
    (hg : SmoothTest (exterior K a) g) (b : ℝ) (hb : 0 < b) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Ioo 0 b, ∀ r ∈ Ioo 0 t,
      ‖term K T a h s f g t r‖ₑ ≤ ENNReal.ofReal ((t-r) ^ (-(1/2:ℝ))) * M := by
  let Ω := exterior K a
  let U := orbit T a h s f
  obtain ⟨A,_,hA⟩ := window hK op b hb 4 (by norm_num) 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hA
  have hq : (2:ℝ) < 4 := by norm_num
  obtain ⟨C,hC,hcol⟩ := (op.frozen hK).diagonal hq
  have hg' := test_mem hg (ENNReal.ofReal (Real.conjExponent 4))
  let N := ENNReal.ofReal A * eLpNorm f 4 (dx Ω)
  have hN : N < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
  refine ⟨ENNReal.ofReal C * N * eLpNorm g _ (dx Ω),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN) hg'.eLpNorm_lt_top, ?_⟩
  intro t ht r hr
  have hlag : s+r-s ∈ Ioc 0 b := by
    rw [add_sub_cancel_left]
    exact ⟨hr.1,(hr.2.trans ht.2).le⟩
  have hU : eLpNorm (U r) (ENNReal.ofReal 4) (dx Ω) ≤ N := by
    simpa [N, U, Ω, orbit, decay, one_div] using ((hA a ha h hm s (s+r) hlag).1 f hf hs).1
  have hu := (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (hU.trans_lt hN)
  have hi := (op.frozen hK).column_mem hq ha hr.2 hu
  have hp := Window.pairing_le (Real.HolderConjugate.conjExponent (by norm_num : (1:ℝ) < 4))
    hi hg'.eLpNorm_lt_top
  rw [term, eNorm_mul]
  have hh : ‖-h (s+r)‖ₑ ≤ 1 := Window.signedSpeed_le hm false _
  refine (mul_le_of_le_one_left' hh).trans (hp.trans ?_)
  have h := (hcol a ha r t hr.2 _ hu).2.trans (mul_le_mul_right hU _)
  refine (mul_le_mul_left h _).trans_eq ?_
  rw [ENNReal.ofReal_mul hC.le]
  ac_rfl

private theorem scaled {x y : ℝ → ℝ} {c : ℝ} (k : ℝ) (H : Primitive s (-c) x y) :
    Primitive s (k * c) (fun t => -k * x t) (fun t => -k * y t) := by
  refine ⟨fun b hb => (H.integrable b hb).const_mul _, fun b hb => ?_⟩
  rw [integral_const_mul, H.eqn b hb, mul_add, neg_mul_neg]

private theorem integrated (hK : Body K) (op : WindowInputs K T P) (hS : StokesLaws K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hm : MeasurableSpeed h) (s : ℝ)
    (hf : MemLp f 4 (dx (exterior K a))) (hs : Solenoidal (exterior K a) f)
    (hg : SmoothTest (exterior K a) g) (hd : ∀ y, divV g y = 0) :
    let Ω := exterior K a
    let U := orbit T a h s f
    Primitive 0 (pairing Ω f g) (fun t => pairing Ω (U t) g)
      (fun t => pairing Ω (U t) (lap g) + h (s+t) * pairing Ω (U t) (Dx 0 g)) := by
  intro Ω U
  obtain ⟨he,h0⟩ := hS.velocity a ha f hf hs
  have hl := AnnulusBuild.test_lap hg
  have hu (r : ℝ) (hr : 0 < r) : MemLp (U r) 4 (dx Ω) :=
    (Tested.velocity_mem (window hK op) (by norm_num) (by finiteness)
      ha hm (lt_add_of_pos_right s hr) hf hs).1
  have hsol (r : ℝ) (hr : 0 < r) : Solenoidal Ω (U r) :=
    ((op.compose hK).1 false 4 (by norm_num) a ha h hm s (s+r)
      (lt_add_of_pos_right s hr) f ⟨by simpa using hf,hs⟩).2.1
  refine variation (primitive_of_stokes he h0 hg hd)
    (fun t ht => (formula hK op ha hm s hf hs hg t ht).2)
    (fun t ht => (formula hK op ha hm s hf hs hl t ht).2)
    (fun t ht => (formula hK op ha hm s hf hs (Tested.smooth_Dx hg 0) t ht).1)
    ?_ ?_ (term_bound hK op ha hm s hf hs hl)
  · intro r hr
    exact scaled (h (s+r)) (primitive_of_stokes (impulse_equation hK op hS ha (hu r hr) r)
      (impulse_trace hK op hS ha (hu r hr) (hsol r hr) r) hg hd)
  · intro r hr t ht
    exact continuousAt_const.mul
      ((impulse_equation hK op hS ha (hu r hr) r t ht _ hl (div_lap hg hd)).continuousAt)

/-- Forward velocity clause of `MildWeak.SpatialLaws`. The extra qualitative
input concerns only zero drift. The integrated formula gives continuity
for the two derivative tests before we differentiate the original pairing. -/
theorem forward (hK : Body K) (op : WindowInputs K T P) (hS : StokesLaws K T) :
    ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
      ∀ s : ℝ, ∀ f, MemLp f 4 (dx (exterior K a)) → Solenoidal (exterior K a) f →
      let Ω := exterior K a
      let U := fun t => T.forward a h t s f
      MildWeak.Equation Ω h s U ∧ MildWeak.Trace Ω s U (pairing Ω f) := by
  intro a ha h hh hm s f hf hs Ω U
  constructor
  · intro t ht g hg hd
    have ht' := sub_pos.mpr ht
    have hl := integrated hK op hS ha hm s hf hs (AnnulusBuild.test_lap hg) (div_lap hg hd)
    have hx := integrated hK op hS ha hm s hf hs (Tested.smooth_Dx hg 0) (div_dx hg hd 0)
    have hc : ContinuousAt (fun r => h (s+r)) (t-s) :=
      (hh.comp (continuous_const.add continuous_id)).continuousAt
    have he := (integrated hK op hS ha hm s hf hs hg hd).deriv ht'
      ((hl.continuousAt ht').add (hc.mul (hx.continuousAt ht')))
    simpa only [Function.comp_def, orbit, add_sub_cancel, mul_one, U, Ω] using
      he.comp t ((hasDerivAt_id' t).sub_const s)
  · intro g hg hd
    simpa only [Function.comp_def, orbit, add_sub_cancel, U, Ω] using
      (integrated hK op hS ha hm s hf hs hg hd).trace.comp (elapsed_time s)

end Finn.DuhamelForward
