-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution
public import Finn.WindowDual
public import Finn.WindowVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Window

/-!
Reflecting the clock for the adjoint makes composition and Duhamel identical
in the two directions. The drift argument always denotes the original speed.
-/

def flow (T : Evolution) (b : Bool) (a : ℝ) (h : Speed) (t s : ℝ) : Field → Field :=
  if b then T.adjoint a h (-s) (-t) else T.forward a h t s

/-- Bookkeeping for the two kinds of input to a forward propagation step. -/
structure Step (X : Type) where
  run : ℝ → Speed → ℝ → ℝ → X → Field
  good : Set Plane → ℝ≥0∞ → X → Prop
  size : Set Plane → X → ℝ≥0∞ → ℝ≥0∞
  loss : ℝ

def velocity (T : Evolution) (b : Bool) : Step Field where
  run := flow T b
  good Ω p f := MemLp f p (dx Ω) ∧ Solenoidal Ω f
  size Ω f p := eLpNorm f p (dx Ω)
  loss := 0

def stress (T : Evolution) : Step Force where
  run := T.divergence
  good Ω p F := MemLp F p (dx Ω)
  size := tensorNorm
  loss := 1/2

variable {X : Type}

def Bound (K : Set Plane) (U : Step X) (k q : ℝ) (r : ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h →
    ∀ s t : ℝ, t-s ∈ Ioc 0 k → ∀ f, U.good (exterior K a) (ENNReal.ofReal q) f →
      eLpNorm (U.run a h t s f) r (dx (exterior K a)) ≤
        ENNReal.ofReal (C * decay (t-s) q r U.loss) *
          U.size (exterior K a) f (ENNReal.ofReal q)

def Estimate (K : Set Plane) (U : Step X) (k q : ℝ) (r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Bound K U k q r C

def Low (K : Set Plane) (T : Evolution) : Prop :=
  ∀ b k, 0 < k → ∀ q : ℝ, 1 < q → ∀ r : ℝ, q ≤ r → r ≤ 2 →
    Estimate K (velocity T b) k q (ENNReal.ofReal r)

def LowGradient (K : Set Plane) (T : Evolution) : Prop :=
  ∀ k, 0 < k → ∀ q : ℝ, 1 < q → ∀ r : ℝ, q ≤ r → r ≤ 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h →
      ∀ s t : ℝ, t-s ∈ Ioc 0 k → ∀ g : Field,
      MemLp g (ENNReal.ofReal q) (dx (exterior K a)) → Solenoidal (exterior K a) g →
        tensorNorm (exterior K a) (grad (T.adjoint a h t s g)) (ENNReal.ofReal r) ≤
          ENNReal.ofReal (C * decay (t-s) q (ENNReal.ofReal r) (1/2)) *
            eLpNorm g (ENNReal.ofReal q) (dx (exterior K a))

abbrev Projection := ℝ → Field → Field

def Helmholtz (K : Set Plane) (P : Projection) : Prop :=
  ∀ p : ℝ, 1 < p → ∃ D : ℝ, 0 < D ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ g : Field,
    MemLp g (ENNReal.ofReal p) (dx (exterior K a)) →
      MemLp (P a g) (ENNReal.ofReal p) (dx (exterior K a)) ∧
      Solenoidal (exterior K a) (P a g) ∧
      eLpNorm (P a g) (ENNReal.ofReal p) (dx (exterior K a)) ≤
        ENNReal.ofReal D * eLpNorm g (ENNReal.ofReal p) (dx (exterior K a))

/-- Pairings against projected tests, including the minus sign from integration
by parts for a tensor input. Only tests with integrable left pairing are used. -/
def Duality (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    ∀ q : ℝ, 2 ≤ q → ∀ r : ℝ, q ≤ r → ∀ g : Field,
    let Ω := exterior K a
    MemLp g (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) →
    (∀ b f, (velocity T b).good Ω (ENNReal.ofReal q) f →
      Integrable (fun y => inner ℝ (flow T b a h t s f y) (g y)) (dx Ω) →
      pairing Ω (flow T b a h t s f) g = pairing Ω f (flow T (!b) a h (-s) (-t) (P a g))) ∧
    (∀ F : Force, MemLp F (ENNReal.ofReal q) (dx Ω) →
      Integrable (fun y => inner ℝ (T.divergence a h t s F y) (g y)) (dx Ω) →
      pairing Ω (T.divergence a h t s F) g =
        -(∫ y, pair (F y) (grad (T.adjoint a h t s (P a g)) y) ∂dx Ω))

def Propagates (K : Set Plane) (T : Evolution) (U : Step X) (b : Bool) (q : ℝ) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    ∀ f, U.good (exterior K a) (ENNReal.ofReal q) f →
    let u := U.run a h t s f
    AEStronglyMeasurable u (dx (exterior K a)) ∧ Solenoidal (exterior K a) u ∧
    ∀ t' > t, U.run a h t' s f =ᵐ[dx (exterior K a)] flow T b a h t' t u

def Composition (K : Set Plane) (T : Evolution) : Prop :=
  (∀ b q, 1 < q → Propagates K T (velocity T b) b q) ∧
  (∀ q, 2 ≤ q → Propagates K T (stress T) false q)

/-- Only the diagonal input l > 2 is needed in the Duhamel inequality.
Here u is the time lag from the integration time to t. -/
def DuhamelTop (K : Set Plane) (T : Evolution) : Prop :=
  ∀ b k, 0 < k → ∀ l : ℝ, 2 < l → ∃ D : ℝ, 0 < D ∧
    ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h →
    ∀ s t : ℝ, t-s ∈ Ioc 0 k → ∀ f, (velocity T b).good (exterior K a) (ENNReal.ofReal l) f →
    let Ω := exterior K a
    eLpNorm (flow T b a h t s f) ⊤ (dx Ω) ≤
      ENNReal.ofReal (D * decay (t-s) l ⊤ 0) * eLpNorm f (ENNReal.ofReal l) (dx Ω) +
      ENNReal.ofReal D * ∫⁻ u in Ioo 0 (t-s),
        ENNReal.ofReal (decay u l ⊤ (1/2)) *
          eLpNorm (flow T b a h (t-u) s f) (ENNReal.ofReal l) (dx Ω)


variable {K : Set Plane} {T : Evolution} {P : Projection} {b : Bool}
  {U : Step X} {k q r l d A B : ℝ} {R : ℝ≥0∞}

theorem decay_pos {τ : ℝ} (h : 0 < τ) (q : ℝ) (R : ℝ≥0∞) (d : ℝ) :
    0 < decay τ q R d := Real.rpow_pos_of_pos h _

theorem Bound.mono (hb : Bound K U k q R A) (h : A ≤ B) : Bound K U k q R B := by
  intro a ha v hv s t ht f hf
  refine (hb a ha v hv s t ht f hf).trans (mul_le_mul_left ?_ _)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (decay_pos ht.1 _ _ _).le)

/-- Half-time exponents telescope for every intermediate finite exponent.
The scale factor is independent of the time interval and of l. -/
theorem decay_half {τ : ℝ} (hτ : 0 < τ) (hl : 0 < l) :
    decay (τ/2) l R 0 * decay (τ/2) q (ENNReal.ofReal l) d =
      decay (1/2) q R d * decay τ q R d := by
  unfold decay
  rw [← Real.rpow_add (by positivity), ENNReal.toReal_inv (ENNReal.ofReal l),
    ENNReal.toReal_ofReal hl.le,
    ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hτ.le,
    show (1:ℝ)/2 * τ = τ/2 by ring]
  congr 1
  ring

theorem Estimate.compose (hi : Estimate K U k q (ENNReal.ofReal l))
    (ho : Estimate K (velocity T b) k l R) (hl : 0 < l)
    (hc : Propagates K T U b q)
    (hf : ∀ Ω f, U.good Ω (ENNReal.ofReal q) f → U.size Ω f (ENNReal.ofReal q) < ⊤) :
    Estimate K U k q R := by
  obtain ⟨A, ha, ho⟩ := ho
  obtain ⟨B, hb, hi⟩ := hi
  refine ⟨A * B * decay (1/2) q R U.loss,
    mul_pos (mul_pos ha hb) (decay_pos (by norm_num) _ _ _), ?_⟩
  intro a has v hv s t ht f hgood
  let m := (s+t)/2
  have hst := ht.1
  have htk := ht.2
  have h1 : m-s ∈ Ioc 0 k := by dsimp [m]; constructor <;> linarith
  have h2 : t-m ∈ Ioc 0 k := by dsimp [m]; constructor <;> linarith
  obtain ⟨_, hs, he⟩ := hc a has v hv s m (sub_pos.mp h1.1) f hgood
  have hu := hi a has v hv s m h1 f hgood
  have hm' : MemLp (U.run a v m s f) (ENNReal.ofReal l) (dx (exterior K a)) :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hl).ne').mpr
      (hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf _ _ hgood)))
  rw [eLpNorm_congr_ae (he t (sub_pos.mp h2.1))]
  refine (ho a has v hv m t h2 _ ⟨hm', hs⟩).trans ((mul_le_mul_right hu _).trans ?_)
  change ENNReal.ofReal (A * decay (t-m) l R 0) * _ ≤ _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_pos ha (decay_pos h2.1 _ _ _)).le,
    show t-m = (t-s)/2 by dsimp [m]; ring,
    show m-s = (t-s)/2 by dsimp [m]; ring,
    mul_mul_mul_comm A _ B, decay_half hst hl, ← mul_assoc]

theorem velocity_finite (T : Evolution) (b : Bool) (q : ℝ) (Ω : Set Plane) (f : Field)
    (hf : (velocity T b).good Ω (ENNReal.ofReal q) f) :
    (velocity T b).size Ω f (ENNReal.ofReal q) < ⊤ :=
  hf.1.eLpNorm_lt_top

theorem stress_finite (T : Evolution) (q : ℝ) (Ω : Set Plane) (F : Force)
    (hf : (stress T).good Ω (ENNReal.ofReal q) F) :
    (stress T).size Ω F (ENNReal.ofReal q) < ⊤ :=
  (matrix_memLp hf).eLpNorm_lt_top

theorem conj_anti (hq : 1 < q) (hqr : q ≤ r) :
    Real.conjExponent r ≤ Real.conjExponent q := by
  have h := Real.HolderConjugate.conjExponent hq
  have h' := Real.HolderConjugate.conjExponent (hq.trans_le hqr)
  apply (inv_le_inv₀ h.symm.pos h'.symm.pos).mp
  rw [← h'.one_sub_inv, ← h.one_sub_inv]
  exact sub_le_sub_left ((inv_le_inv₀ h'.pos h.pos).mpr hqr) _

theorem conj_le_two (hq : 2 ≤ q) : Real.conjExponent q ≤ 2 := by
  simpa only [Real.HolderConjugate.two_two.conjExponent_eq] using
    conj_anti (by norm_num) hq

theorem decay_conj {τ : ℝ} (hq : 1 < q) (hr : 1 < r) :
    decay τ (Real.conjExponent r) (ENNReal.ofReal (Real.conjExponent q)) d =
      decay τ q (ENNReal.ofReal r) d := by
  have h := Real.HolderConjugate.conjExponent hq
  have h' := Real.HolderConjugate.conjExponent hr
  unfold decay
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal h.symm.nonneg,
    ENNReal.toReal_ofReal h'.nonneg, one_div, ← h.one_sub_inv, ← h'.one_sub_inv]
  congr 1
  ring


/-- Transfer a low-exponent bound through the Helmholtz projection and
pairings. The test estimate contains no norm of the propagated output. -/
private theorem dualize (hp : Helmholtz K P) (hq : 1 < q) (hqr : q ≤ r)
    (hc : Propagates K T U b q) (ha : 0 < A)
    (htest : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h →
      ∀ s t : ℝ, t-s ∈ Ioc 0 k → ∀ f, U.good (exterior K a) (ENNReal.ofReal q) f →
      ∀ g : Field, let Ω := exterior K a
      MemLp g (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) →
      MemLp (P a g) (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) → Solenoidal Ω (P a g) →
      Integrable (fun y => inner ℝ (U.run a h t s f y) (g y)) (dx Ω) →
      ‖pairing Ω (U.run a h t s f) g‖ₑ ≤ U.size Ω f (ENNReal.ofReal q) *
        (ENNReal.ofReal (A * decay (t-s) (Real.conjExponent r)
          (ENNReal.ofReal (Real.conjExponent q)) U.loss) *
          eLpNorm (P a g) (ENNReal.ofReal (Real.conjExponent r)) (dx Ω))) :
    Estimate K U k q (ENNReal.ofReal r) := by
  have hr := hq.trans_le hqr
  have hrp := Real.HolderConjugate.conjExponent hr
  obtain ⟨D, hd, hproj⟩ := hp _ hrp.symm.lt
  refine ⟨D * A, mul_pos hd ha, ?_⟩
  intro a has v hv s t ht f hf
  have hu := (hc a has v hv s t (sub_pos.mp ht.1) f hf).1
  let : SigmaFinite (dx (exterior K a)) := by unfold dx; infer_instance
  apply norm_le_of_test hrp hu
  intro g hg hi
  obtain ⟨hg', hs, hb⟩ := hproj a has g hg
  have hh := htest a has v hv s t ht f hf g hg hg' hs hi
  rw [decay_conj hq hr] at hh
  refine hh.trans ((mul_le_mul_right (mul_le_mul_right hb _) _).trans ?_)
  rw [mul_assoc D, ENNReal.ofReal_mul hd.le]
  exact le_of_eq (by ac_rfl)

theorem high (hl : Low K T) (hp : Helmholtz K P) (hd : Duality K T P)
    (hc : Composition K T) (b : Bool) (hk : 0 < k) (hq : 2 ≤ q) (hqr : q ≤ r) :
    Estimate K (velocity T b) k q (ENNReal.ofReal r) := by
  have hq' : 1 < q := by linarith
  have hrp := Real.HolderConjugate.conjExponent (hq'.trans_le hqr)
  obtain ⟨A, ha, hb⟩ := hl (!b) k hk _ hrp.symm.lt _ (conj_anti hq' hqr) (conj_le_two hq)
  apply dualize hp hq' hqr (hc.1 b q hq') ha
  intro a has v hv s t ht f hf g Ω hg hg' hs hi
  have hts : -s - -t = t-s := by ring
  have h := hb a has v hv (-t) (-s) (by rwa [hts]) (P a g) ⟨hg', hs⟩
  rw [hts] at h
  have hfin := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg'.eLpNorm_lt_top)
  change ‖pairing Ω (flow T b a v t s f) g‖ₑ ≤ _
  rw [(hd a has v hv s t (sub_pos.mp ht.1) q hq r hqr g hg).1 b f hf hi]
  exact (pairing_le (Real.HolderConjugate.conjExponent hq') hf.1 hfin).trans
    (mul_le_mul_right h _)

theorem stress_finite_estimate (hg : LowGradient K T) (hp : Helmholtz K P)
    (hd : Duality K T P) (hc : Composition K T)
    (hk : 0 < k) (hq : 2 ≤ q) (hqr : q ≤ r) :
    Estimate K (stress T) k q (ENNReal.ofReal r) := by
  have hq' : 1 < q := by linarith
  have hrp := Real.HolderConjugate.conjExponent (hq'.trans_le hqr)
  obtain ⟨A, ha, hb⟩ := hg k hk _ hrp.symm.lt _ (conj_anti hq' hqr) (conj_le_two hq)
  apply dualize hp hq' hqr (hc.2 q hq) ha
  intro a has v hv s t ht F hf g Ω htest hg' hs hi
  have h := hb a has v hv s t ht (P a g) hg' hs
  have hfin := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg'.eLpNorm_lt_top)
  change ‖pairing Ω (T.divergence a v t s F) g‖ₑ ≤ _
  rw [(hd a has v hv s t (sub_pos.mp ht.1) q hq r hqr g htest).2 F hf hi, eNorm_neg]
  exact (tensor_pairing_le (Real.HolderConjugate.conjExponent hq') hf hfin).trans
    (mul_le_mul_right h _)

theorem finite_estimate (hl : Low K T) (hp : Helmholtz K P) (hd : Duality K T P)
    (hc : Composition K T) (b : Bool) (hk : 0 < k) (hq : 1 < q) (hqr : q ≤ r) :
    Estimate K (velocity T b) k q (ENNReal.ofReal r) := by
  rcases le_total r 2 with hr | hr
  · exact hl b k hk q hq r hqr hr
  rcases le_total 2 q with h | h
  · exact high hl hp hd hc b hk h hqr
  exact (hl b k hk q hq 2 h le_rfl).compose (high hl hp hd hc b hk le_rfl hr)
    (by norm_num) (hc.1 b q hq) (velocity_finite T b q)


theorem decay_diagonal {τ : ℝ} (hl : 0 < l) : decay τ l (ENNReal.ofReal l) 0 = 1 := by
  simp [decay, ENNReal.toReal_ofReal hl.le]

/-- The time singularity in the endpoint estimate is integrable precisely
in the range l > 2. Its integral gains half a power relative to the free term. -/
theorem top_kernel (hl : 2 < l) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ τ ∈ Ioc (0 : ℝ) k,
      (∫⁻ u in Ioo 0 τ, ENNReal.ofReal (decay u l ⊤ (1/2))) ≤
        ENNReal.ofReal (B * decay τ l ⊤ 0) := by
  have hi : 1/l < 1/2 := one_div_lt_one_div_of_lt (by norm_num) hl
  have h : 0 < 1/2 - 1/l := by linarith
  refine ⟨k ^ (1/2:ℝ) / (1/2-1/l), by positivity, ?_⟩
  intro τ hτ
  simp only [decay, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, zero_add]
  rw [lintegral_power hτ.1 (by linarith), show -(1/2+1/l)+1 = 1/2-1/l by ring,
    Real.rpow_sub hτ.1, Real.rpow_neg hτ.1.le, div_eq_mul_inv (τ ^ (1/2:ℝ)) (τ ^ (1/l)),
    mul_div_right_comm]
  apply ENNReal.ofReal_le_ofReal
  have := hτ.1
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2 (by norm_num)) h.le)
    (by positivity)

private theorem top_constant {D Z : ℝ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < D)
    (hz : 0 < Z) (N : ℝ≥0∞) :
    ENNReal.ofReal (D * Z) * N + ENNReal.ofReal D *
      (ENNReal.ofReal (B * Z) * (ENNReal.ofReal A * N)) =
      ENNReal.ofReal ((D + D * B * A) * Z) * N := by
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul hd.le, ENNReal.ofReal_mul hb.le,
    ENNReal.ofReal_mul (mul_pos hd hb).le, ENNReal.ofReal_mul (mul_pos (mul_pos hd hb) ha).le,
    add_mul]
  congr 1
  ac_rfl

theorem diagonal_top (hi : DuhamelTop K T) (hk : 0 < k) (hl : 2 < l)
    (he : Estimate K (velocity T b) k l (ENNReal.ofReal l)) :
    Estimate K (velocity T b) k l ⊤ := by
  obtain ⟨A, ha, hb⟩ := he
  obtain ⟨B, hB, hker⟩ := top_kernel hl hk
  obtain ⟨D, hd, htop⟩ := hi b k hk l hl
  refine ⟨D + D * B * A, by positivity, ?_⟩
  intro a has v hv s t ht f hf
  let N := eLpNorm f (ENNReal.ofReal l) (dx (exterior K a))
  have hn : N < ⊤ := velocity_finite T b l _ f hf
  have hbound (u : ℝ) (hu : u ∈ Ioo 0 (t-s)) :
      eLpNorm (flow T b a v (t-u) s f) (ENNReal.ofReal l) (dx (exterior K a)) ≤
        ENNReal.ofReal A * N := by
    have hτ : t-u-s ∈ Ioc 0 k := by
      constructor <;> linarith [hu.1, hu.2, ht.2]
    have h := hb a has v hv s (t-u) hτ f hf
    change eLpNorm _ _ _ ≤ ENNReal.ofReal (A * decay (t-u-s) l (ENNReal.ofReal l) 0) * N at h
    rwa [decay_diagonal (by linarith : 0 < l), mul_one] at h
  refine (htop a has v hv s t ht f hf).trans ?_
  change _ ≤ ENNReal.ofReal ((D + D * B * A) * decay (t-s) l ⊤ 0) * N
  rw [← top_constant ha hB hd (decay_pos ht.1 _ _ _)]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  refine le_trans ?_ (mul_le_mul_left (hker _ ht) _)
  rw [← lintegral_mul_const' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn).ne]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact mul_le_mul_right (hbound u hu) _


/-- Complete either family of finite-output bounds by a last half-step
from l = q + 2 to infinity. This avoids a two-ended time singularity. -/
theorem extend_top (hl : Low K T) (hp : Helmholtz K P) (hd : Duality K T P)
    (hc : Composition K T) (hi : DuhamelTop K T) (hk : 0 < k) (hq : 1 < q)
    (hprop : Propagates K T U b q)
    (hf : ∀ Ω f, U.good Ω (ENNReal.ofReal q) f → U.size Ω f (ENNReal.ofReal q) < ⊤)
    (he : ∀ r : ℝ, q ≤ r → Estimate K U k q (ENNReal.ofReal r))
    (hr : ENNReal.ofReal q ≤ R) : Estimate K U k q R := by
  rcases eq_or_ne R ⊤ with rfl | hR
  · have h : 2 < q+2 := by linarith
    have hv := finite_estimate hl hp hd hc b hk (show 1 < q+2 by linarith) le_rfl
    exact (he (q+2) (by linarith)).compose (diagonal_top hi hk h hv)
      (by linarith) hprop hf
  · have h := ENNReal.toReal_mono hR hr
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] at h
    simpa only [ENNReal.ofReal_toReal hR] using he R.toReal h

/-! ## Reduction of the low estimates to the Duhamel inequalities -/

/-- Velocity or full matrix gradient of a velocity at exponent r. -/
def output (j : Bool) (Ω : Set Plane) (r : ℝ) (u : Field) : ℝ≥0∞ :=
  if j then tensorNorm Ω (grad u) (ENNReal.ofReal r)
  else eLpNorm u (ENNReal.ofReal r) (dx Ω)

def loss (j : Bool) : ℝ := if j then 1/2 else 0

/-- Preliminary regularity from the Volterra construction. The bound is
allowed to depend on the input field, initial time, scale and speed. -/
def WeightedGradient (K : Set Plane) (T : Evolution) : Prop :=
  ∀ b k, 0 < k → ∀ q : ℝ, 1 < q → q ≤ 2 →
    ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s : ℝ,
    ∀ f, (velocity T b).good (exterior K a) (ENNReal.ofReal q) f →
      ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ τ ∈ Ioc 0 k, ENNReal.ofReal (τ ^ (1/2:ℝ)) *
        output true (exterior K a) q (flow T b a h (s+τ) s f) ≤ M

/-- Duhamel with the Stokes estimates inserted. The integrand still contains
the unknown gradient norm in the input space, including for q = r. -/
def DuhamelLow (K : Set Plane) (T : Evolution) : Prop :=
  ∀ b j k, 0 < k → ∀ q : ℝ, 1 < q → ∀ r : ℝ, q ≤ r → r ≤ 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s : ℝ,
    ∀ f, (velocity T b).good (exterior K a) (ENNReal.ofReal q) f →
    ∀ τ ∈ Ioc 0 k,
    let Ω := exterior K a
    output j Ω r (flow T b a h (s+τ) s f) ≤
      ENNReal.ofReal (C * decay τ q (ENNReal.ofReal r) (loss j)) *
        eLpNorm f (ENNReal.ofReal q) (dx Ω) +
      ENNReal.ofReal C * ∫⁻ u in Ioo 0 τ,
        ENNReal.ofReal (decay (τ-u) q (ENNReal.ofReal r) (loss j)) *
          output true Ω q (flow T b a h (s+u) s f)

theorem diagonal_gradient (hw : WeightedGradient K T) (hd : DuhamelLow K T)
    (b : Bool) (hk : 0 < k) (hq : 1 < q) (hq' : q ≤ 2) :
    ∃ L : ℝ, 0 < L ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s : ℝ,
    ∀ f, (velocity T b).good (exterior K a) (ENNReal.ofReal q) f →
    ∀ τ ∈ Ioc 0 k,
      output true (exterior K a) q (flow T b a h (s+τ) s f) ≤
        ENNReal.ofReal (L * τ ^ (-(1/2:ℝ))) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨C, hc, hC⟩ := hd b true k hk q hq q le_rfl hq'
  obtain ⟨L, hl, hL⟩ := volterra hk hc
  refine ⟨L, hl, ?_⟩
  intro a ha h hh s f hf
  apply hL _ hf.1.eLpNorm_lt_top _ (hw b k hk q hq hq' a ha h hh s f hf)
  have hdiag (u : ℝ) : decay u q (ENNReal.ofReal q) (loss true) = u ^ (-(1/2:ℝ)) := by
    simp [decay, loss, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
  simpa only [hdiag] using hC a ha h hh s f hf

theorem low_exponent (j : Bool) (hq : 1 < q) (hqr : q ≤ r) (hr : r ≤ 2) :
    loss j + 1/q - ((ENNReal.ofReal r)⁻¹).toReal ∈ Ico (0:ℝ) 1 := by
  have hq' : 0 < q := by linarith
  have hr' : 0 < r := by linarith
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr'.le, ← one_div]
  have h1 := one_div_le_one_div_of_le hq' hqr
  have h2 := one_div_le_one_div_of_le hr' hr
  have h3 := one_div_lt_one_div_of_lt (by norm_num) hq
  cases j <;> simp only [loss, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

theorem low_output (hw : WeightedGradient K T) (hd : DuhamelLow K T)
    (b j : Bool) (hk : 0 < k) (hq : 1 < q) (hqr : q ≤ r) (hr : r ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h →
    ∀ s t : ℝ, t-s ∈ Ioc 0 k → ∀ f, (velocity T b).good (exterior K a) (ENNReal.ofReal q) f →
      output j (exterior K a) r (flow T b a h t s f) ≤
        ENNReal.ofReal (D * decay (t-s) q (ENNReal.ofReal r) (loss j)) *
          eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨L, hl, hL⟩ := diagonal_gradient hw hd b hk hq (hqr.trans hr)
  obtain ⟨C, hc, hC⟩ := hd b j k hk q hq r hqr hr
  obtain ⟨he, he'⟩ := low_exponent j hq hqr hr
  obtain ⟨D, hD, hb⟩ := duhamel_gain hk hc hl he he'
  refine ⟨D, hD, ?_⟩
  intro a ha h hh s t ht f hf
  have h1 := hC a ha h hh s f hf _ ht
  rw [add_sub_cancel] at h1
  exact h1.trans (hb _ hf.1.eLpNorm_lt_top _ (hL a ha h hh s f hf) _ ht)

theorem low_of_duhamel (hw : WeightedGradient K T) (hd : DuhamelLow K T) : Low K T :=
  fun b _ hk _ hq _ hqr hr => low_output hw hd b false hk hq hqr hr

theorem gradient_of_duhamel (hw : WeightedGradient K T) (hd : DuhamelLow K T) :
    LowGradient K T := by
  intro k hk q hq r hqr hr
  obtain ⟨D, hD, hb⟩ := low_output hw hd true true hk hq hqr hr
  refine ⟨D, hD, ?_⟩
  intro a ha h hh s t ht g hg hs
  have hts : -s - -t = t-s := by ring
  have h1 := hb a ha h hh (-t) (-s) (by rwa [hts]) g ⟨hg, hs⟩
  simpa only [output, loss, flow, ite_true, neg_neg, hts] using h1

end Finn.Window
