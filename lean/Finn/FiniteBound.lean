-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteBound

open Finn.Finite EnergyTest

/-! A finite time energy estimate from the common scalar identities.
We compare two times using the later velocity as the spatial test.
The averaging argument below needs no time continuity of the velocity. -/

section Averaging

variable {B g : ℝ → ℝ} {a b k t h : ℝ}

private theorem integral_le_on (hab : a ≤ b) (hf : IntervalIntegrable B volume a b)
    (hg : IntervalIntegrable g volume a b)
    (hle : ∀ᵐ x ∂volume.restrict (Ioo a b), B x ≤ g x) :
    (∫ x in a..b, B x) ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_ae_restrict (hf.1.mono_set Ioo_subset_Ioc_self)
    (hg.1.mono_set Ioo_subset_Ioc_self) hle

/-- The integral of a backward difference reduces to the last interval
when the function vanishes before the initial time. -/
private theorem last_interval (hB : Integrable B)
    (hz : ∀ x ≤ 0, B x = 0) (hh : 0 < h) :
    (∫ x in (0:ℝ)..t, B x - B (x - h)) = ∫ x in t - h..t, B x := by
  have hi : Integrable (fun x => B (x - h)) :=
    (measurePreserving_sub_right volume h).integrable_comp_of_integrable hB
  have he : (∫ x in 0 - h..(0:ℝ), B x) = 0 := by
    have hle : 0 - h ≤ 0 := by linarith
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hz x hx.2)
  rw [intervalIntegral.integral_sub hB.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' hB.intervalIntegrable
      hB.intervalIntegrable hB.intervalIntegrable, he, sub_zero]

/-- The good times need only have full measure. For a positive lag we
may translate their exceptional set. For a fixed good endpoint we can
bound its value by the preceding average plus the lag times its slope. -/
private theorem average_bound {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂volume.restrict (Ioo 0 k), P x)
    (hB : Integrable B) (hz : ∀ x ≤ 0, B x = 0)
    (hg : IntegrableOn g (Ioo 0 k)) (hn : ∀ x, 0 ≤ g x)
    (hd : ∀ x ∈ Ioo 0 k, P x → ∀ y < x, (y ≤ 0 ∨ P y) →
      B x - B y ≤ (x - y) * g x)
    (ht : t ∈ Ioo 0 k) (hp : P t) :
    B t ≤ ∫ x in (0:ℝ)..t, g x := by
  have hg' : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
      (hg.mono_set (Ioo_subset_Ioo le_rfl ht.2.le))
  have ha := (ae_restrict_iff' measurableSet_Ioo).mp hP
  have hl : Tendsto (fun h : ℝ => B t - h * g t) (𝓝[>] 0) (𝓝 (B t)) := by
    have hc : Continuous (fun h : ℝ => B t - h * g t) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0)
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1)]
    with h hh hlt
  change 0 < h at hh
  change h < t at hlt
  have hi : Integrable (fun x => B (x - h)) :=
    (measurePreserving_sub_right volume h).integrable_comp_of_integrable hB
  -- Integrating the backward difference bounds the last interval from above.
  have hu : (∫ x in (0:ℝ)..t, B x - B (x - h)) ≤ ∫ x in (0:ℝ)..t, h * g x := by
    apply integral_le_on ht.1.le (hB.sub hi).intervalIntegrable (hg'.const_mul h)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae ha,
      ae_restrict_of_ae ((measurePreserving_sub_right volume h).quasiMeasurePreserving.ae ha)]
      with x hx hx' hy
    have hxt : x ∈ Ioo 0 k := ⟨hx.1, hx.2.trans ht.2⟩
    have hgood : x - h ≤ 0 ∨ P (x - h) :=
      or_iff_not_imp_left.mpr fun hy' => hy ⟨lt_of_not_ge hy', (sub_lt_self x hh).trans hxt.2⟩
    simpa only [Pi.sub_apply, sub_sub_cancel] using
      hd x hxt (hx' hxt) (x - h) (sub_lt_self _ hh) hgood
  rw [last_interval hB hz hh, intervalIntegral.integral_const_mul] at hu
  -- Comparison with the fixed endpoint bounds the same interval from below.
  have hd' : (∫ _ in t - h..t, B t - h * g t) ≤ ∫ x in t - h..t, B x := by
    apply integral_le_on (sub_le_self _ hh.le) intervalIntegrable_const hB.intervalIntegrable
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae ha] with x hx hx'
    have hxt : x ∈ Ioo 0 k := ⟨(sub_pos.mpr hlt).trans hx.1, hx.2.trans ht.2⟩
    have he := hd t ht hp x hx.2 (.inr (hx' hxt))
    have hm := mul_le_mul_of_nonneg_right (show t - x ≤ h by linarith [hx.1]) (hn t)
    linarith only [he, hm]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hd'
  exact (mul_le_mul_iff_right₀ hh).mp (hd'.trans hu)

end Averaging

open EnergyVariational (col)

variable {Ω : Set Plane} {k s t : ℝ} {u b c e : Flow} {G : Stress}

private theorem self_nonneg (Ω : Set Plane) (v : Field) : 0 ≤ pairing Ω v v := by
  unfold pairing
  simp_rw [real_inner_self_eq_norm_sq]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem self_eq {v : Field} (hv : MemLp v 2 (dx Ω)) :
    ENNReal.ofReal (pairing Ω v v) = eLpNorm v 2 (dx Ω) ^ 2 := by
  have he := kinetic_eq (u := fun _ => v) (s := 0) hv
  rw [pairing, ofReal_integral_eq_lintegral_ofReal (inner_integrable hv hv)
    (ae_of_all _ fun x => by simp only [Pi.zero_apply, real_inner_self_eq_norm_sq]; positivity)]
  simp_rw [real_inner_self_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact he.symm

private theorem twice_pairing {v w : Field} (hv : MemLp v 2 (dx Ω)) (hw : MemLp w 2 (dx Ω)) :
    2 * pairing Ω v w ≤ pairing Ω v v + pairing Ω w w := by
  unfold pairing
  rw [← integral_const_mul, ← integral_add (inner_integrable hv hv) (inner_integrable hw hw)]
  apply integral_mono ((inner_integrable hv hw).const_mul _)
    ((inner_integrable hv hv).add (inner_integrable hw hw))
  intro y
  simp only [Pi.add_apply, real_inner_self_eq_norm_sq]
  linarith only [norm_sub_sq_real (v y) (w y), sq_nonneg ‖v y - w y‖]

private theorem self_int (hu : MemLp (Function.uncurry u) 2 (cylinder Ω k)) :
    IntegrableOn (fun x => pairing Ω (u x) (u x)) (Ioo 0 k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (inner_integrable hu hu).integral_prod_left

private theorem pairing_int (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    {v : Field} (hv : MemLp v 2 (dx Ω)) :
    IntegrableOn (fun x => pairing Ω (b x) v) (Ioo 0 k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (inner_integrable hb (hv.comp_snd _)).integral_prod_left

/-- Squared spatial norms of three fields, used for both the test and the load. -/
private def squares (Ω : Set Plane) (b c e : Flow) (x : ℝ) : ℝ :=
  pairing Ω (b x) (b x) + pairing Ω (c x) (c x) + pairing Ω (e x) (e x)

private theorem squares_nonneg (Ω : Set Plane) (b c e : Flow) (x : ℝ) :
    0 ≤ squares Ω b c e x :=
  add_nonneg (add_nonneg (self_nonneg _ _) (self_nonneg _ _)) (self_nonneg _ _)

private theorem squares_int (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    (hc : MemLp (Function.uncurry c) 2 (cylinder Ω k))
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω k)) :
    IntegrableOn (squares Ω b c e) (Ioo 0 k) :=
  ((self_int hb).add (self_int hc)).add (self_int he)

private theorem squares_eq (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    (hc : MemLp (Function.uncurry c) 2 (cylinder Ω k))
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω k)) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 k), ENNReal.ofReal (squares Ω b c e x) =
      kinetic Ω b x + kinetic Ω c x + kinetic Ω e x := by
  filter_upwards [DualMild.slices hb, DualMild.slices hc, DualMild.slices he] with x hx hy hz
  rw [squares, ENNReal.ofReal_add (add_nonneg (self_nonneg _ _) (self_nonneg _ _))
    (self_nonneg _ _), ENNReal.ofReal_add (self_nonneg _ _) (self_nonneg _ _),
    self_eq hx, self_eq hy, self_eq hz]
  rfl

private structure Good (Ω : Set Plane) (u b c e : Flow) (G : Stress) (t : ℝ) : Prop where
  trace : ZeroTrace Ω (u t) (G t)
  sol : Solenoidal Ω (u t)
  test : ∀ v D, ZeroTrace Ω v D → Solenoidal Ω v →
    pairing Ω (u t) v = ∫ x in (0:ℝ)..t, rates Ω b c e v D x

private theorem good_ae (H : Slices Ω k u b c e G) (hc : Common Ω k u b c e) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 k), Good Ω u b c e G t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, H.trace, hc] with t ht hz he
  refine ⟨hz.1, hz.2, fun v D hv hd => ?_⟩
  rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  exact he v D hv hd

private theorem rates_int (H : Slices Ω k u b c e G) (ht : Good Ω u b c e G t) :
    IntegrableOn (rates Ω b c e (u t) (G t)) (Ioo 0 k) :=
  ((pairing_int H.body ht.trace.1).add (pairing_int H.left (ht.trace.2.1.eval 0))).add
    (pairing_int H.right (ht.trace.2.1.eval 1))

private theorem rates_le (H : Slices Ω k u b c e G) (ht : Good Ω u b c e G t) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 k), 2 * rates Ω b c e (u t) (G t) x ≤
      squares Ω u (col G 0) (col G 1) t + squares Ω b c e x := by
  filter_upwards [DualMild.slices H.body, DualMild.slices H.left, DualMild.slices H.right]
    with x hb hc he
  unfold rates squares col
  linarith only [twice_pairing hb ht.trace.1, twice_pairing hc (ht.trace.2.1.eval 0),
    twice_pairing he (ht.trace.2.1.eval 1)]

private theorem subinterval {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 k))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ k) : IntervalIntegrable f volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
    (hf.mono_set (Ioo_subset_Ioo hs ht))

/-- Integrate Young's inequality with the spatial test fixed at time t. -/
private theorem work_le (H : Slices Ω k u b c e G) (ht : Good Ω u b c e G t)
    (hs : 0 ≤ s) (hst : s ≤ t) (htk : t ≤ k) :
    2 * (∫ x in s..t, rates Ω b c e (u t) (G t) x) ≤
      (t - s) * squares Ω u (col G 0) (col G 1) t + ∫ x in s..t, squares Ω b c e x := by
  have hr := subinterval (rates_int H ht) hs hst htk
  have hl := subinterval (squares_int H.body H.left H.right) hs hst htk
  let A := squares Ω u (col G 0) (col G 1) t
  have ha : IntervalIntegrable (fun _ => A) volume s t := intervalIntegrable_const
  have he := integral_le_on hst (hr.const_mul 2) (ha.add hl)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs htk) (rates_le H ht))
  simp only [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ha hl, intervalIntegral.integral_const, smul_eq_mul] at he
  exact he

private def corrected (Ω : Set Plane) (k : ℝ) (u b c e : Flow) : ℝ → ℝ :=
  (Ioo 0 k).indicator fun t => pairing Ω (u t) (u t) - ∫ x in (0:ℝ)..t, squares Ω b c e x

private theorem corrected_zero (Ω : Set Plane) (k : ℝ) (u b c e : Flow) (s : ℝ) (hs : s ≤ 0) :
    corrected Ω k u b c e s = 0 :=
  indicator_of_notMem (fun h : s ∈ Ioo 0 k => hs.not_gt h.1) _

private theorem corrected_at (ht : t ∈ Ioo 0 k) :
    corrected Ω k u b c e t = pairing Ω (u t) (u t) - ∫ x in (0:ℝ)..t, squares Ω b c e x :=
  indicator_of_mem ht _

private theorem corrected_int (hk : 0 < k) (H : Slices Ω k u b c e G) :
    Integrable (corrected Ω k u b c e) := by
  have hi := subinterval (squares_int H.body H.left H.right) le_rfl hk.le le_rfl
  have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hk.le] at hp
  have hj := (hp.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  exact ((self_int H.vel).sub hj).integrable_indicator measurableSet_Ioo

/-- Subtract the two identities with the same test. At time zero the
primitive vanishes independently of the value assigned to the flow there. -/
private theorem increment (H : Slices Ω k u b c e G) (ht : t ∈ Ioo 0 k)
    (hgood : Good Ω u b c e G t) (hs : 0 ≤ s) (hst : s < t)
    (hp : s = 0 ∨ Good Ω u b c e G s) :
    corrected Ω k u b c e t - corrected Ω k u b c e s ≤
      (t - s) * squares Ω u (col G 0) (col G 1) t := by
  let R := rates Ω b c e (u t) (G t)
  let L := squares Ω b c e
  have he : 2 * (∫ x in (0:ℝ)..s, R x) ≤
      corrected Ω k u b c e s + (∫ x in (0:ℝ)..s, L x) + pairing Ω (u t) (u t) := by
    rcases hs.eq_or_lt with h | h
    · subst s
      simpa [corrected_zero Ω k u b c e 0 le_rfl] using self_nonneg Ω (u t)
    · have hg := hp.resolve_left h.ne'
      have hmem : s ∈ Ioo 0 k := ⟨h, hst.trans ht.2⟩
      rw [corrected_at hmem, ← hg.test _ _ hgood.trace hgood.sol, sub_add_cancel]
      exact twice_pairing hg.trace.1 hgood.trace.1
  have hr := rates_int H hgood
  have hl := squares_int H.body H.left H.right
  have hsk := (hst.trans ht.2).le
  have hw := work_le H hgood hs hst.le ht.2.le
  rw [← intervalIntegral.integral_interval_sub_left (subinterval hr le_rfl ht.1.le ht.2.le)
        (subinterval hr le_rfl hs hsk),
      ← intervalIntegral.integral_interval_sub_left (subinterval hl le_rfl ht.1.le ht.2.le)
        (subinterval hl le_rfl hs hsk),
      ← hgood.test _ _ hgood.trace hgood.sol] at hw
  rw [corrected_at ht]
  dsimp only [R, L] at he
  linarith only [he, hw]

private theorem corrected_le (hk : 0 < k) (H : Slices Ω k u b c e G)
    (hc : Common Ω k u b c e) (ht : t ∈ Ioo 0 k) (hp : Good Ω u b c e G t) :
    corrected Ω k u b c e t ≤ ∫ x in (0:ℝ)..t, squares Ω u (col G 0) (col G 1) x := by
  have hg : IntegrableOn (squares Ω u (col G 0) (col G 1)) (Ioo 0 k) :=
    squares_int H.vel (H.grad.eval 0) (H.grad.eval 1)
  refine average_bound (good_ae H hc) (corrected_int hk H) (corrected_zero Ω k u b c e)
    hg (squares_nonneg _ _ _ _) ?_ ht hp
  intro x hx hgood y hy hy'
  rcases le_or_gt y 0 with h | h
  · have hi := increment H hx hgood le_rfl hx.1 (.inl rfl)
    rw [corrected_zero Ω k u b c e 0 le_rfl] at hi
    rw [corrected_zero Ω k u b c e y h]
    exact hi.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h x)
      (squares_nonneg _ _ _ _ _))
  · exact increment H hx hgood h.le hy (.inr (hy'.resolve_left h.not_ge))

/-- Time integral of the squared spatial L² norms of the velocity,
both gradient columns and the three loads. -/
def total (Ω : Set Plane) (k : ℝ) (u b c e : Flow) (G : Stress) : ℝ≥0∞ :=
  ∫⁻ x in Ioo 0 k, kinetic Ω u x + kinetic Ω (col G 0) x + kinetic Ω (col G 1) x +
    (kinetic Ω b x + kinetic Ω c x + kinetic Ω e x)

/-- The zero-initial scalar identities give an essential bound with
constant one in the squared norms. -/
theorem kinetic_le (hk : 0 < k) (H : Slices Ω k u b c e G) (hc : Common Ω k u b c e) :
    total Ω k u b c e G < ⊤ ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 k), kinetic Ω u t ≤ total Ω k u b c e G := by
  let g := squares Ω u (col G 0) (col G 1)
  let L := squares Ω b c e
  have hg : IntegrableOn g (Ioo 0 k) := squares_int H.vel (H.grad.eval 0) (H.grad.eval 1)
  have hL : IntegrableOn L (Ioo 0 k) := squares_int H.body H.left H.right
  have hi : IntegrableOn (fun x => g x + L x) (Ioo 0 k) := hg.add hL
  have hn (x : ℝ) : 0 ≤ g x + L x :=
    add_nonneg (squares_nonneg _ _ _ _ _) (squares_nonneg _ _ _ _ _)
  have he : total Ω k u b c e G = ENNReal.ofReal (∫ x in (0:ℝ)..k, g x + L x) := by
    rw [total, intervalIntegral.integral_of_le hk.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    apply lintegral_congr_ae
    filter_upwards [squares_eq (c := col G 0) (e := col G 1) H.vel (H.grad.eval 0)
      (H.grad.eval 1), squares_eq H.body H.left H.right] with x ha hb
    dsimp only [g, L]
    rw [ENNReal.ofReal_add (squares_nonneg _ _ _ _ _) (squares_nonneg _ _ _ _ _), ha, hb]
  rw [he]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, good_ae H hc] with t ht hp
  rw [kinetic, ← self_eq hp.trace.1]
  apply ENNReal.ofReal_le_ofReal
  have h := corrected_le hk H hc ht hp
  rw [corrected_at ht] at h
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2.le
    (ae_of_all _ hn) (subinterval hi le_rfl hk.le le_rfl))
  rw [intervalIntegral.integral_add (subinterval hg le_rfl ht.1.le ht.2.le)
    (subinterval hL le_rfl ht.1.le ht.2.le)]
  exact sub_le_iff_le_add.mp h

/-- Essential spatial L² boundedness for the finite linear problem.
Openness is part of the solver interface. The estimate works on any set. -/
theorem bounded (ho : IsOpen Ω) (hk : 0 < k) (H : Slices Ω k u b c e G)
    (hc : Common Ω k u b c e) : Bounded Ω k u := by
  have _ := ho
  obtain ⟨hf, he⟩ := kinetic_le hk H hc
  refine ⟨total Ω k u b c e G ^ (1 / 2 : ℝ), ENNReal.rpow_lt_top_of_nonneg
    (by norm_num) hf.ne, ?_⟩
  filter_upwards [he] with t ht
  have h := ENNReal.rpow_le_rpow ht (by norm_num : (0:ℝ) ≤ 1 / 2)
  rw [kinetic, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2:ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at h
  exact h

end Finn.FiniteBound
