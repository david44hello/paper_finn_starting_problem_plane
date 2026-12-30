-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution
public import Finn.WindowCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Window

/-! ## Lemma 2 from the Stokes estimates and weak integral identities

The zero-speed part of T is the Stokes family. This module derives both
Duhamel inequalities used in `window_of_duhamel`. The inputs to
`window_of_stokes` include no norm estimates on the drift evolution other
than the nonuniform preliminary bound from its construction.
-/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {q r k τ : ℝ} {b j : Bool} {a : ℝ} {h : Speed}

/-- The portions of (ds) needed here. In particular there is no assumed
estimate for the action of the Stokes family on a divergence. -/
def Stokes (K : Set Plane) (T : Evolution) : Prop :=
  (∀ j q, 1 < q → ∀ r : ℝ, q ≤ r → r ≤ 2 → ∃ C : ℝ, 0 < C ∧
    ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t : ℝ, s < t →
    ∀ f : Field, MemLp f (ENNReal.ofReal q) (dx (exterior K a)) → Solenoidal (exterior K a) f →
      output j (exterior K a) r (T.forward a 0 t s f) ≤
        ENNReal.ofReal (C * decay (t-s) q (ENNReal.ofReal r) (loss j)) *
          eLpNorm f (ENNReal.ofReal q) (dx (exterior K a))) ∧
  (∀ q : ℝ, 2 < q → ∃ C : ℝ, 0 < C ∧
    ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t : ℝ, s < t →
    ∀ f : Field, MemLp f (ENNReal.ofReal q) (dx (exterior K a)) → Solenoidal (exterior K a) f →
      eLpNorm (T.forward a 0 t s f) ⊤ (dx (exterior K a)) ≤
        ENNReal.ofReal (C * decay (t-s) q ⊤ 0) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)))

def signedSpeed (b : Bool) (h : Speed) (t : ℝ) := if b then h (-t) else -h t

def component (j : Bool) (i : Fin 2) (u : Field) : Field := if j then Dx i u else u

/-- Embed a vector in the first column. Its tensor divergence is ∂₁. -/
def column (f : Field) : Force := fun y => ![f y, 0]

/-- Weak Duhamel formula in the pairing with a single test field. The
time integral is required to be defined, including for derivative tests. -/
def Tested (Ω : Set Plane) (p : ℝ≥0∞) (τ : ℝ) (v w : Field) (d : Speed) (G : Flow) : Prop :=
  ∀ g : Field, MemLp g p (dx Ω) → Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω) →
    IntegrableOn (fun u => d u * pairing Ω (G u) g) (Ioo 0 τ) ∧
    pairing Ω v g = pairing Ω w g + ∫ u in Ioo 0 τ, d u * pairing Ω (G u) g

/-- For low exponents use the projected first derivative. At high exponents
write the same drift in divergence form, using the lag as time variable. -/
def Formulas (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ b a, a ∈ Ioc (0 : ℝ) (1/4) → ∀ h, MeasurableSpeed h →
    ∀ s : ℝ, ∀ τ : ℝ, 0 < τ → ∀ q : ℝ, 1 < q →
    ∀ f, (velocity T b).good (exterior K a) (ENNReal.ofReal q) f →
    let Ω := exterior K a
    let v := fun u => flow T b a h (s+u) s f
    let w := T.forward a 0 τ 0 f
    (∀ r : ℝ, q ≤ r → r ≤ 2 → ∀ j i,
      Tested Ω (ENNReal.ofReal (Real.conjExponent r)) τ (component j i (v τ)) (component j i w)
        (fun u => signedSpeed b h (s+u))
        (fun u => component j i (T.forward a 0 τ u (P a (Dx 0 (v u)))))) ∧
    (2 < q → Tested Ω 1 τ (v τ) w (fun u => signedSpeed b h (s+τ-u))
      (fun u => T.divergence a 0 τ (τ-u) (column (v (τ-u)))))

theorem signedSpeed_le (hh : MeasurableSpeed h) (b : Bool) (u : ℝ) :
    ‖signedSpeed b h u‖ₑ ≤ 1 := by
  have h1 (t : ℝ) : ‖h t‖ₑ ≤ 1 := by
    rw [Real.eNorm_eq_ofReal (hh.2 t).1]
    exact ENNReal.ofReal_le_one.mpr (hh.2 t).2
  cases b <;> simp [signedSpeed, h1]

private theorem tested_bound {p : ℝ≥0∞} {v w : Field} {d : Speed} {G : Flow}
    {A : ℝ≥0∞} {B : ℝ → ℝ≥0∞} (ht : Tested Ω p τ v w d G)
    (hd : ∀ t, ‖d t‖ₑ ≤ 1) {g : Field} (hg : MemLp g p (dx Ω))
    (hi : Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω))
    (hw : ‖pairing Ω w g‖ₑ ≤ A * eLpNorm g p (dx Ω))
    (hG : ∀ u ∈ Ioo 0 τ, ‖pairing Ω (G u) g‖ₑ ≤ B u * eLpNorm g p (dx Ω)) :
    ‖pairing Ω v g‖ₑ ≤ (A + ∫⁻ u in Ioo 0 τ, B u) * eLpNorm g p (dx Ω) := by
  rw [(ht g hg hi).2, add_mul]
  refine (eNorm_add_le _ _).trans (add_le_add hw ?_)
  rw [← lintegral_mul_const' _ _ hg.eLpNorm_lt_top.ne]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [eNorm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hd u)).trans (hG u hu)

private theorem dx_meas (i : Fin 2) (v : Field) : Measurable (Dx i v) :=
  measurable_fderiv_apply_const ℝ v (axis i)

theorem dx_norm_le (i : Fin 2) (v : Field) (Ω : Set Plane) (p : ℝ≥0∞) :
    eLpNorm (Dx i v) p (dx Ω) ≤ tensorNorm Ω (grad v) p := by
  apply eLpNorm_mono (dx_meas i v).aestronglyMeasurable
  intro y
  rw [matrixSize, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.le_sqrt (norm_nonneg _)
    (by positivity)]
  exact Finset.single_le_sum (f := fun j => ‖grad v y j‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i)

theorem grad_norm_le (v : Field) (Ω : Set Plane) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    tensorNorm Ω (grad v) p ≤
      eLpNorm (Dx 0 v) p (dx Ω) + eLpNorm (Dx 1 v) p (dx Ω) := by
  have hm : Measurable (fun y => matrixSize (grad v y)) := by
    simp only [matrixSize, Fin.sum_univ_two, grad]
    have h0 := dx_meas 0 v
    have h1 := dx_meas 1 v
    fun_prop
  rw [← eLpNorm_norm _ (dx_meas 0 v).aestronglyMeasurable,
    ← eLpNorm_norm _ (dx_meas 1 v).aestronglyMeasurable]
  refine le_trans (eLpNorm_mono hm.aestronglyMeasurable ?_) (eLpNorm_add_le hp)
  intro y
  simp only [Pi.add_apply, matrixSize, Fin.sum_univ_two, grad,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (add_nonneg
      (norm_nonneg _) (norm_nonneg _))]
  rw [Real.sqrt_le_iff]
  have h := mul_nonneg (norm_nonneg (Dx 0 v y)) (norm_nonneg (Dx 1 v y))
  exact ⟨by positivity, by nlinarith⟩

theorem column_size (f : Field) (Ω : Set Plane) (p : ℝ≥0∞) (hf : MemLp f p (dx Ω)) :
    MemLp (column f) p (dx Ω) ∧ tensorNorm Ω (column f) p = eLpNorm f p (dx Ω) := by
  constructor
  · have hm : Continuous (fun v : Vec => (![v, 0] : Tensor)) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    apply hf.of_le (hm.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    apply ae_of_all
    intro y
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    fin_cases i <;> simp
  · simpa [tensorNorm, matrixSize, column, Fin.sum_univ_two] using
      (eLpNorm_norm (p := p) f hf.aestronglyMeasurable)


/- At a finite exponent the pairing estimate also holds for an infinite
upper bound. A test of zero norm vanishes almost everywhere. -/
private theorem tested_finite {v w : Field} {d : Speed} {G : Flow}
    {A : ℝ≥0∞} {B : ℝ → ℝ≥0∞} (hr : 1 < r)
    (ht : Tested Ω (ENNReal.ofReal (Real.conjExponent r)) τ v w d G)
    (hv : AEStronglyMeasurable v (dx Ω))
    (hd : ∀ t, ‖d t‖ₑ ≤ 1)
    (hw : eLpNorm w (ENNReal.ofReal r) (dx Ω) ≤ A)
    (hG : ∀ u ∈ Ioo 0 τ, eLpNorm (G u) (ENNReal.ofReal r) (dx Ω) ≤ B u) :
    eLpNorm v (ENNReal.ofReal r) (dx Ω) ≤ A + ∫⁻ u in Ioo 0 τ, B u := by
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have hp := Real.HolderConjugate.conjExponent hr
  apply norm_le_of_test hp hv
  intro g hg hi
  have bound {z : Field} {D : ℝ≥0∞} (hz : eLpNorm z (ENNReal.ofReal r) (dx Ω) ≤ D) :
      ‖pairing Ω z g‖ₑ ≤ D * eLpNorm g (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) := by
    rcases lt_or_eq_of_le (le_top : D ≤ ⊤) with hD | rfl
    · have hm := (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hp.pos).ne').mpr
        (hz.trans_lt hD)
      exact (pairing_le hp hm hg.eLpNorm_lt_top).trans (mul_le_mul_left hz _)
    by_cases h0 : eLpNorm g (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) = 0
    · have he := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp.symm.pos).ne').mp h0
      have hpair : pairing Ω z g = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [he] with y hy
        simp [hy]
      simp [hpair]
    · rw [ENNReal.top_mul h0]
      exact le_top
  exact tested_bound ht hd hg hi (bound hw) (fun u hu => bound (hG u hu))

private theorem tested_top {v w : Field} {d : Speed} {G : Flow}
    {A : ℝ≥0∞} {B : ℝ → ℝ≥0∞} (ht : Tested Ω 1 τ v w d G)
    (hv : AEStronglyMeasurable v (dx Ω))
    (hd : ∀ t, ‖d t‖ₑ ≤ 1) (hw : eLpNorm w ⊤ (dx Ω) ≤ A)
    (hG : ∀ u ∈ Ioo 0 τ, eLpNorm (G u) ⊤ (dx Ω) ≤ B u) :
    eLpNorm v ⊤ (dx Ω) ≤ A + ∫⁻ u in Ioo 0 τ, B u := by
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  apply norm_top_le_of_test hv
  intro g hg hi
  exact tested_bound ht hd hg hi ((pairing_top_le hg).trans (mul_le_mul_left hw _))
    fun u hu => (pairing_top_le hg).trans (mul_le_mul_left (hG u hu) _)

private theorem component_le (i : Fin 2) (j : Bool) (Ω : Set Plane) (r : ℝ) (u : Field) :
    eLpNorm (component j i u) (ENNReal.ofReal r) (dx Ω) ≤ output j Ω r u := by
  cases j
  · exact le_rfl
  · exact dx_norm_le i u Ω _

private theorem assemble {u : Field} {A : ℝ≥0∞} (hr : 1 < r)
    (h : ∀ i, eLpNorm (component j i u) (ENNReal.ofReal r) (dx Ω) ≤ A) :
    output j Ω r u ≤ A + A := by
  cases j
  · exact (h 0).trans (le_add_right le_rfl)
  · have hr' : 1 ≤ ENNReal.ofReal r := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le
    exact (grad_norm_le u Ω hr').trans (add_le_add (h 0) (h 1))

private theorem double_constant {C x : ℝ} (hc : 0 < C) (hx : 0 < x) (N I : ℝ≥0∞) :
    (ENNReal.ofReal (C*x) * N + ENNReal.ofReal C * I) +
      (ENNReal.ofReal (C*x) * N + ENNReal.ofReal C * I) =
    ENNReal.ofReal ((C+C)*x) * N + ENNReal.ofReal (C+C) * I := by
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hc.le hc.le, add_mul, add_mul]
  ac_rfl

/-- Test each column before assuming any regularity in time of the gradient.
At an infinite input norm the positive kernel gives an infinite majorant. -/
theorem duhamelLow_of_formulas (hs : Stokes K T) (hp : Helmholtz K P) (hc : Composition K T)
    (hf : Formulas K T P) : DuhamelLow K T := by
  intro b j k hk q hq r hqr hr
  obtain ⟨C, hC, hS⟩ := hs.1 j q hq r hqr hr
  obtain ⟨H, hH, hP⟩ := hp q hq
  let D := C + C*H
  have hd : 0 < D := by unfold D; positivity
  have h1 : C ≤ D := le_add_of_nonneg_right (by positivity)
  have h2 : C * H ≤ D := le_add_of_nonneg_left hC.le
  refine ⟨D+D, add_pos hd hd, ?_⟩
  intro a ha h hh s f hgood τ ht Ω
  let v (u : ℝ) := flow T b a h (s+u) s f
  let X (u : ℝ) := output true Ω q (v u)
  let Z (u : ℝ) := decay u q (ENNReal.ofReal r) (loss j)
  have hz {u : ℝ} (hu : 0 < u) : 0 < Z u := decay_pos hu _ _ _
  have ht' := ht.1
  have hv : AEStronglyMeasurable (v τ) (dx Ω) :=
    (hc.1 b q hq a ha h hh s (s+τ) (by linarith) f hgood).1
  rw [← double_constant hd (hz ht')]
  apply assemble (hq.trans_le hqr)
  intro i
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hv' : AEStronglyMeasurable (component j i (v τ)) (dx Ω) := by
    cases j
    · exact hv
    · exact (dx_meas _ _).aestronglyMeasurable
  have he := (hf b a ha h hh s τ ht' q hq f hgood).1 r hqr hr j i
  refine tested_finite (hq.trans_le hqr) he hv' (fun _ => signedSpeed_le hh _ _) ?_ ?_
  · have hh' := hS a ha 0 τ ht' f hgood.1 hgood.2
    rw [sub_zero] at hh'
    exact (component_le _ _ _ _ _).trans (hh'.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (hz ht').le)) _))
  · intro u hu
    rcases lt_or_eq_of_le (le_top : X u ≤ ⊤) with hX | hX
    case inr =>
      change _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (Z (τ-u)) * X u)
      rw [hX, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hz (sub_pos.mpr hu.2))).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne']
      exact le_top
    have hDx : eLpNorm (Dx 0 (v u)) (ENNReal.ofReal q) (dx Ω) ≤ X u :=
      dx_norm_le _ _ _ _
    have hm' := (memLp_iff_eLpNorm_of_ne_zero
      (ENNReal.ofReal_pos.mpr (show 0 < q by linarith)).ne').mpr (hDx.trans_lt hX)
    obtain ⟨hg, hsol, hb⟩ := hP a ha _ hm'
    have hs' := hS a ha u τ hu.2 _ hg hsol
    have hP' := hb.trans (mul_le_mul_right hDx _)
    refine (component_le _ _ _ _ _).trans (hs'.trans ((mul_le_mul_right hP' _).trans ?_))
    change ENNReal.ofReal (C * Z (τ-u)) * (ENNReal.ofReal H * X u) ≤
      ENNReal.ofReal D * (ENNReal.ofReal (Z (τ-u)) * X u)
    rw [ENNReal.ofReal_mul hC.le, ← mul_assoc, mul_right_comm (ENNReal.ofReal C),
      ← ENNReal.ofReal_mul hC.le, mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _

/-- The original interface for the weighted Volterra comparison. -/
theorem duhamelLow (hs : Stokes K T) (hp : Helmholtz K P) (hc : Composition K T)
    (_hw : WeightedGradient K T) (hf : Formulas K T P) : DuhamelLow K T :=
  duhamelLow_of_formulas hs hp hc hf

private theorem zero_speed : MeasurableSpeed 0 :=
  ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩

/-- The Stokes derivative estimate at infinity follows by applying the
finite divergence estimate to one column, then ordinary Stokes smoothing. -/
theorem stokes_derivative (hs : Stokes K T) (hp : Helmholtz K P) (hc : Composition K T)
    (hd : Duality K T P) (hg : LowGradient K T) (hk : 0 < k) (hq : 2 < q) :
    ∃ B : ℝ, 0 < B ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t : ℝ, t-s ∈ Ioc 0 k →
    ∀ g : Field, MemLp g (ENNReal.ofReal q) (dx (exterior K a)) →
      eLpNorm (T.divergence a 0 t s (column g)) ⊤ (dx (exterior K a)) ≤
        ENNReal.ofReal (B * decay (t-s) q ⊤ (1/2)) *
        eLpNorm g (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨A, ha, hS⟩ := hs.2 q hq
  obtain ⟨B, hb, hB⟩ := stress_finite_estimate hg hp hd hc hk hq.le le_rfl
  refine ⟨A * B * decay (1/2) q ⊤ (1/2),
    mul_pos (mul_pos ha hb) (decay_pos (by norm_num) _ _ _), ?_⟩
  intro a has s t ht g hgood
  let m := (s+t)/2
  have hst := ht.1
  have htk := ht.2
  have h1 : m-s ∈ Ioc 0 k := by dsimp [m]; constructor <;> linarith
  have h2 : t-m ∈ Ioc 0 k := by dsimp [m]; constructor <;> linarith
  obtain ⟨hcol, hnorm⟩ := column_size g _ _ hgood
  obtain ⟨_, hsol, he⟩ := hc.2 q hq.le a has 0 zero_speed s m (sub_pos.mp h1.1) _ hcol
  have hu := hB a has 0 zero_speed s m h1 _ hcol
  change eLpNorm (T.divergence a 0 m s (column g)) (ENNReal.ofReal q) (dx (exterior K a)) ≤
    ENNReal.ofReal (B * decay (m-s) q (ENNReal.ofReal q) (1/2)) *
      tensorNorm (exterior K a) (column g) (ENNReal.ofReal q) at hu
  rw [hnorm] at hu
  have hq' : 0 < q := by linarith
  have hm := (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hq').ne').mpr
    (hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgood.eLpNorm_lt_top))
  refine (eLpNorm_congr_ae (p := ⊤) (he t (sub_pos.mp h2.1))).trans_le ?_
  refine (hS a has m t (sub_pos.mp h2.1) _ hm hsol).trans ((mul_le_mul_right hu _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos ha (decay_pos h2.1 _ _ _)).le,
    show t-m = (t-s)/2 by dsimp [m]; ring,
    show m-s = (t-s)/2 by dsimp [m]; ring,
    mul_mul_mul_comm A _ B, decay_half hst hq', ← mul_assoc]

theorem duhamelTop (hs : Stokes K T) (hp : Helmholtz K P) (hc : Composition K T)
    (hd : Duality K T P) (hl : Low K T) (hg : LowGradient K T)
    (hf : Formulas K T P) : DuhamelTop K T := by
  intro b k hk q hq
  have hq' : 1 < q := by linarith
  obtain ⟨A, ha, hS⟩ := hs.2 q hq
  obtain ⟨B, _, hB⟩ := stokes_derivative hs hp hc hd hg hk hq
  obtain ⟨C, _, hC⟩ := finite_estimate hl hp hd hc b hk hq' le_rfl
  let D := max A B
  have h1 : A ≤ D := le_max_left _ _
  have h2 : B ≤ D := le_max_right _ _
  have hD := ha.trans_le h1
  refine ⟨D, hD, ?_⟩
  intro a has h hh s t ht f hgood Ω
  have ht' := ht.1
  have hst := sub_pos.mp ht'
  have hid := (hf b a has h hh s (t-s) ht' q hq' f hgood).2 hq
  dsimp only at hid
  simp only [add_sub_cancel, show ∀ u : ℝ, s + (t-s-u) = t-u by intro u; ring] at hid
  have hv := (hc.1 b q hq' a has h hh s t hst f hgood).1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine tested_top hid hv (fun _ => signedSpeed_le hh _ _) ?_ ?_
  · have hh' := hS a has 0 (t-s) ht' f hgood.1 hgood.2
    rw [sub_zero] at hh'
    exact hh'.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (decay_pos ht' _ _ _).le)) _)
  · intro u hu
    have htime : t-u-s ∈ Ioc 0 k := by constructor <;> linarith [hu.1, hu.2, ht.2]
    have h := hC a has h hh s (t-u) htime f hgood
    have hm := (memLp_iff_eLpNorm_of_ne_zero
      (ENNReal.ofReal_pos.mpr (show 0 < q by linarith)).ne').mpr
        (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgood.1.eLpNorm_lt_top))
    have htime' : t-s-(t-s-u) ∈ Ioc 0 k := by
      rw [sub_sub_cancel]
      exact ⟨hu.1, hu.2.le.trans ht.2⟩
    have h' := hB a has _ _ htime' _ hm
    rw [sub_sub_cancel] at h'
    refine h'.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right h2 (decay_pos hu.1 _ _ _).le)) _

end Finn.Window
