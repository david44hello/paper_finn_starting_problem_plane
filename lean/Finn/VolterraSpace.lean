-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.WindowStokes
public import Finn.VolterraSolve

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraSpace

open Window

/-! ## Low-exponent construction on one exterior domain

The unknown is the vector field ∂₁v in the full L^q space. The projection
is applied inside the kernel. Only the zero-speed forward family is used.
The flag `j` selects velocity (false) or its derivative in direction `i`
(true), consistently with `Window.component`.
-/

abbrev X (Ω : Set Plane) (q : ℝ) := Lp Vec (ENNReal.ofReal q) (dx Ω)

def Good (Ω : Set Plane) (q : ℝ) (f : Field) : Prop :=
  MemLp f (ENNReal.ofReal q) (dx Ω) ∧ Solenoidal Ω f

variable {K Ω : Set Plane} {T : Evolution} {P : Projection} {a q t : ℝ}
  {f : Field} {j : Bool} {i : Fin 2}

theorem exponent_fact (hq : 1 < q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le⟩

open Classical in
def pack (Ω : Set Plane) (q : ℝ) (f : Field) : X Ω q :=
  if h : MemLp f (ENNReal.ofReal q) (dx Ω) then h.toLp f else 0

theorem pack_eq (hf : MemLp f (ENNReal.ofReal q) (dx Ω)) :
    pack Ω q f = hf.toLp f := dite_eq_left hf

/-- Extend by zero at nonpositive lags. The norm estimates below prove
membership for every admissible datum and every positive lag. -/
def free (K : Set Plane) (T : Evolution) (a q : ℝ) (j : Bool) (i : Fin 2)
    (f : Field) (t : ℝ) : X (exterior K a) q :=
  if 0 < t then pack (exterior K a) q (component j i (T.forward a 0 t 0 f)) else 0

def projected (K : Set Plane) (T : Evolution) (P : Projection) (a q : ℝ)
    (j : Bool) (i : Fin 2) (t : ℝ) (x : X (exterior K a) q) : X (exterior K a) q :=
  free K T a q j i (P a x) t

/-- Diagonal estimates, uniform in the scale, for each of the three
components needed in the integral equation and the reconstruction. -/
theorem stokes_bound (hs : Stokes K T) (hq : 1 < q) (hq' : q ≤ 2) (j : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ i : Fin 2, ∀ t : ℝ, 0 < t →
      ∀ f, Good (exterior K a) q f →
      eLpNorm (component j i (T.forward a 0 t 0 f)) (ENNReal.ofReal q) (dx (exterior K a)) ≤
        ENNReal.ofReal (C * t ^ (-loss j)) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨C, hC, h⟩ := hs.1 j q hq q le_rfl hq'
  refine ⟨C, hC, ?_⟩
  intro a ha i t ht f hf
  have h' := h a ha 0 t ht f hf.1 hf.2
  have hd : decay t q (ENNReal.ofReal q) (loss j) = t ^ (-loss j) := by
    simp [decay, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
  rw [sub_zero, hd] at h'
  cases j
  · exact h'
  · exact (dx_norm_le i _ _ _).trans h'

theorem component_mem (hs : Stokes K T) (hq : 1 < q) (hq' : q ≤ 2)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hf : Good (exterior K a) q f) (ht : 0 < t)
    (j : Bool) (i : Fin 2) :
    MemLp (component j i (T.forward a 0 t 0 f)) (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨_, _, h⟩ := stokes_bound hs hq hq' j
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr
    (show 0 < q by linarith)).ne').mpr ((h a ha i t ht f hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top))

theorem free_ae (hs : Stokes K T) (hq : 1 < q) (hq' : q ≤ 2)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hf : Good (exterior K a) q f) (ht : 0 < t)
    (j : Bool) (i : Fin 2) :
    ⇑(free K T a q j i f t) =ᵐ[dx (exterior K a)] component j i (T.forward a 0 t 0 f) := by
  have hm := component_mem hs hq hq' ha hf ht j i
  rw [free, ite_eq_left ht, pack_eq hm]
  exact hm.coeFn_toLp

theorem free_bound (hs : Stokes K T) (hq : 1 < q) (hq' : q ≤ 2) (j : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ i : Fin 2, ∀ t : ℝ, 0 < t →
      ∀ f, Good (exterior K a) q f →
      ‖free K T a q j i f t‖ ≤ C * t ^ (-loss j) * ‖pack (exterior K a) q f‖ := by
  obtain ⟨C, hC, h⟩ := stokes_bound hs hq hq' j
  refine ⟨C, hC, ?_⟩
  intro a ha i t ht f hf
  rw [Lp.norm_def, eLpNorm_congr_ae (free_ae hs hq hq' ha hf ht j i),
    pack_eq hf.1, Lp.norm_toLp]
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hf.1.eLpNorm_ne_top) (h a ha i t ht f hf)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'

theorem projection_good (hp : Helmholtz K P) (hq : 1 < q)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (x : X (exterior K a) q) :
    Good (exterior K a) q (P a x) := by
  obtain ⟨_, _, h⟩ := hp q hq
  obtain ⟨hm, hsol, _⟩ := h a ha x (Lp.memLp x)
  exact ⟨hm, hsol⟩

theorem projected_bound (hs : Stokes K T) (hp : Helmholtz K P)
    (hq : 1 < q) (hq' : q ≤ 2) (j : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ i : Fin 2, ∀ t : ℝ, 0 < t →
      ∀ x : X (exterior K a) q, ‖projected K T P a q j i t x‖ ≤ C * t ^ (-loss j) * ‖x‖ := by
  obtain ⟨C, hC, h⟩ := free_bound hs hq hq' j
  obtain ⟨H, hH, hP⟩ := hp q hq
  refine ⟨C * H, mul_pos hC hH, ?_⟩
  intro a ha i t ht x
  obtain ⟨hm, hsol, hb⟩ := hP a ha x (Lp.memLp x)
  have hp' : ‖pack (exterior K a) q (P a x)‖ ≤ H * ‖x‖ := by
    rw [pack_eq hm, Lp.norm_toLp, Lp.norm_def]
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top x)) hb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hH.le] at h'
  refine (h a ha i t ht _ ⟨hm, hsol⟩).trans ?_
  exact (mul_le_mul_of_nonneg_left hp' (by positivity)).trans_eq (by ring)

/-- The scalar coefficient includes its sign and the shift of the time origin. -/
def Drift (d : Speed) : Prop := Measurable d ∧ ∀ r, ‖d r‖ ≤ 1

theorem signed_drift {h : Speed} (hh : MeasurableSpeed h) (b : Bool) (s : ℝ) :
    Drift (fun r => signedSpeed b h (s+r)) := by
  constructor
  · have hm : Measurable (fun r : ℝ => s+r) := measurable_const.add measurable_id
    cases b
    · exact (hh.1.comp hm).neg
    · exact hh.1.comp hm.neg
  · intro r
    have hv := hh.2 (s+r)
    have hw := hh.2 (-(s+r))
    cases b
    · change ‖-h (s+r)‖ ≤ 1
      rw [norm_neg, Real.norm_of_nonneg hv.1]
      exact hv.2
    · change ‖h (-(s+r))‖ ≤ 1
      rw [Real.norm_of_nonneg hw.1]
      exact hw.2

variable [Fact (1 ≤ ENNReal.ofReal q)] {d : Speed}

/-- The two qualitative assumptions concern only fixed-domain Stokes orbits
and linearity of the projected Stokes action on L^q. The Stokes and
Helmholtz estimates supply all the quantitative operator bounds. -/
structure Inputs (K : Set Plane) (T : Evolution) (P : Projection) (a q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] : Prop where
  scale : a ∈ Ioc (0 : ℝ) (1/4)
  lower : 1 < q
  upper : q ≤ 2
  stokes : Stokes K T
  helmholtz : Helmholtz K P
  linear : ∀ j i t, 0 < t → IsLinearMap ℝ (projected K T P a q j i t)
  orbit : ∀ j i f, Good (exterior K a) q f → StronglyMeasurable (free K T a q j i f)

namespace Inputs

variable (D : Inputs K T P a q)

theorem bounded (D : Inputs K T P a q) (j : Bool) (i : Fin 2) (t : ℝ) :
    IsBoundedLinearMap ℝ (projected K T P a q j i t) := by
  by_cases ht : 0 < t
  · obtain ⟨C, _, h⟩ := projected_bound D.stokes D.helmholtz D.lower D.upper j
    exact (D.linear j i t ht).with_bound _ (h a D.scale i t ht)
  · have he : projected K T P a q j i t = fun _ => 0 := by
      funext x
      exact ite_eq_right ht
    rw [he]
    exact IsBoundedLinearMap.zero

/-- S(t)P or ∂ᵢS(t)P as a continuous linear map on the entire input space. -/
def op (j : Bool) (i : Fin 2) (t : ℝ) :
    X (exterior K a) q →L[ℝ] X (exterior K a) q :=
  (D.bounded j i t).toContinuousLinearMap _

theorem op_apply (j : Bool) (i : Fin 2) (t : ℝ) (x : X (exterior K a) q) :
    D.op j i t x = free K T a q j i (P a x) t := rfl

theorem op_ae (ht : 0 < t) (j : Bool) (i : Fin 2) (x : X (exterior K a) q) :
    ⇑(D.op j i t x) =ᵐ[dx (exterior K a)] component j i (T.forward a 0 t 0 (P a x)) :=
  free_ae D.stokes D.lower D.upper D.scale
    (projection_good D.helmholtz D.lower D.scale x) ht j i

theorem op_bound (j : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 2, ∀ t : ℝ, 0 < t →
      ‖D.op j i t‖ ≤ C * t ^ (-loss j) := by
  obtain ⟨C, hC, h⟩ := projected_bound D.stokes D.helmholtz D.lower D.upper j
  exact ⟨C, hC, fun i t ht => (D.op j i t).opNorm_le_bound
    (by positivity) (h a D.scale i t ht)⟩

def kernel (d : Speed) (j : Bool) (i : Fin 2) (t r : ℝ) :
    X (exterior K a) q →L[ℝ] X (exterior K a) q :=
  d r • D.op j i (t-r)

theorem kernel_apply (d : Speed) (j : Bool) (i : Fin 2) (t r : ℝ)
    (x : X (exterior K a) q) :
    D.kernel d j i t r x = d r • free K T a q j i (P a x) (t-r) := rfl

theorem action (hd : Drift d) (j : Bool) (i : Fin 2) :
    VolterraSolve.Action (D.kernel d j i) := by
  intro x
  have ho := D.orbit j i _ (projection_good D.helmholtz D.lower D.scale x)
  exact (hd.1.comp measurable_snd).stronglyMeasurable.smul
    (ho.comp_measurable (measurable_fst.sub measurable_snd))

theorem kernel_bound (hd : Drift d) (j : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 2, ∀ t : ℝ, ∀ r ∈ Ioo 0 t, ∀ x : X (exterior K a) q,
      ‖D.kernel d j i t r x‖ ≤ C * (t-r) ^ (-loss j) * ‖x‖ := by
  obtain ⟨C, hC, h⟩ := D.op_bound j
  refine ⟨C, hC, ?_⟩
  intro i t r hr x
  change ‖d r • D.op j i (t-r) x‖ ≤ _
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hd.2 r)).trans
    ((D.op j i (t-r)).le_of_opNorm_le (h i _ (sub_pos.mpr hr.2)) x)

/-- Solution for the first derivative. Uniqueness refers to positive times,
since no value at the initial singularity was prescribed. -/
abbrev Solves (d : Speed) (f : Field) (Y : ℝ → X (exterior K a) q) :=
  VolterraSolve.Solution (D.kernel d true 0) (free K T a q true 0 f) Y

theorem solve (solver : VolterraSolve.Target (X (exterior K a) q))
    (hd : Drift d) (hf : Good (exterior K a) q f) :
    ∃ Y, D.Solves d f Y ∧ ∀ Z, D.Solves d f Z → EqOn Y Z (Ioi 0) := by
  obtain ⟨C, hC, hA⟩ := D.kernel_bound hd true
  obtain ⟨G, hG, hg⟩ := free_bound D.stokes D.lower D.upper true
  refine solver _ _ C (G * ‖pack (exterior K a) q f‖) hC (by positivity)
    (D.action hd true 0) (hA 0) (D.orbit true 0 f hf) ?_
  intro t ht
  rw [mul_right_comm]
  exact hg a D.scale 0 t ht f hf

variable {Y : ℝ → X (exterior K a) q} {k : ℝ}

/-- The three Bochner formulas use the same Y. Their interpretation as
spatial derivatives of one representative is separate from this L^q construction. -/
def reconstruct (d : Speed) (f : Field) (Y : ℝ → X (exterior K a) q)
    (j : Bool) (i : Fin 2) (t : ℝ) : X (exterior K a) q :=
  free K T a q j i f t + ∫ r in Ioo 0 t, D.kernel d j i t r (Y r)

theorem first_eq (hY : D.Solves d f Y) (ht : 0 < t) :
    Y t = D.reconstruct d f Y true 0 t := hY.eqn t ht

theorem equation (hY : D.Solves d f Y) (ht : 0 < t) :
    Y t = pack (exterior K a) q (Dx 0 (T.forward a 0 t 0 f)) +
      ∫ r in Ioo 0 t, d r • pack (exterior K a) q
        (Dx 0 (T.forward a 0 (t-r) 0 (P a (Y r)))) := by
  rw [hY.eqn t ht, free, ite_eq_left ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [kernel_apply, free, ite_eq_left (sub_pos.mpr hr.2)]
  rfl

theorem weighted (hY : D.Solves d f Y) (hk : 0 < k) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Ioc 0 k, ENNReal.ofReal (t ^ (1/2:ℝ)) * ‖Y t‖ₑ ≤ M := by
  obtain ⟨M, _, hM⟩ := hY.bound k hk
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, ?_⟩
  intro t ht
  have ht' := ht.1
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hM t ht)

/-- In the scalar majorant the two constants can be chosen together and
before the scale, the drift, and the data. No time regularity of Y is used. -/
theorem majorant (hs : Stokes K T) (hp : Helmholtz K P) (hq : 1 < q) (hq' : q ≤ 2)
    (j : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ} (D : Inputs K T P a q) {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) q f → ∀ Y : ℝ → X (exterior K a) q,
      ∀ i : Fin 2, ∀ t : ℝ, 0 < t →
      ‖free K T a q j i f t‖ₑ + (∫⁻ r in Ioo 0 t, ‖D.kernel d j i t r (Y r)‖ₑ) ≤
        ENNReal.ofReal (C * t ^ (-loss j)) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) +
        ENNReal.ofReal C * ∫⁻ r in Ioo 0 t, ENNReal.ofReal ((t-r) ^ (-loss j)) * ‖Y r‖ₑ := by
  obtain ⟨F, hF, hf₀⟩ := stokes_bound hs hq hq' j
  obtain ⟨A, hA, ha₀⟩ := projected_bound hs hp hq hq' j
  refine ⟨F + A, add_pos hF hA, ?_⟩
  intro a D d hd f hf Y i t ht
  apply add_le_add
  · rw [Lp.eNorm_def, eLpNorm_congr_ae (free_ae hs hq hq' D.scale hf ht j i)]
    exact (hf₀ a D.scale i t ht f hf).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hA.le) (by positivity))) _)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have ht' := sub_pos.mpr hr.2
    rw [← ofReal_norm, ← ofReal_norm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), kernel_apply, norm_smul]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_of_le_one_left (norm_nonneg _) (hd.2 r)).trans ?_
    refine (ha₀ a D.scale i _ ht' (Y r)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hF.le) (by positivity)) (norm_nonneg _)

/-- Eliminate the preliminary weighted constant in the solver specification. -/
theorem solution_bound (hs : Stokes K T) (hp : Helmholtz K P) (hq : 1 < q) (hq' : q ≤ 2)
    (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ} (D : Inputs K T P a q) {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) q f → ∀ {Y}, D.Solves d f Y →
      ∀ t ∈ Ioc 0 k, ‖Y t‖ₑ ≤
        ENNReal.ofReal (L * t ^ (-(1/2:ℝ))) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨C, hC, hm⟩ := majorant hs hp hq hq' true
  obtain ⟨L, hL, h⟩ := Window.volterra hk hC
  refine ⟨L, hL, ?_⟩
  intro a D d hd f hf Y hY
  refine h _ hf.1.eLpNorm_lt_top (fun t => ‖Y t‖ₑ) (D.weighted hY hk) ?_
  intro t ht
  refine le_trans ?_ (hm D hd hf Y 0 t ht.1)
  rw [hY.eqn t ht.1]
  exact (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_integral_le_lintegral_eNorm _))

/-- The uniform bound controls the sum of the norm of the datum and the
integral of the norms, including when the datum vanishes. -/
theorem absolute_bound (hs : Stokes K T) (hp : Helmholtz K P) (hq : 1 < q) (hq' : q ≤ 2)
    (hk : 0 < k) (j : Bool) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ} (D : Inputs K T P a q) {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) q f → ∀ {Y}, D.Solves d f Y →
      ∀ i : Fin 2, ∀ t ∈ Ioc 0 k,
      ‖free K T a q j i f t‖ₑ + (∫⁻ r in Ioo 0 t, ‖D.kernel d j i t r (Y r)‖ₑ) ≤
        ENNReal.ofReal (L * t ^ (-loss j)) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨C, hC, hm⟩ := majorant hs hp hq hq' j
  obtain ⟨L, hL, h⟩ := solution_bound hs hp hq hq' hk
  have he : loss j ∈ Ico (0 : ℝ) 1 := by cases j <;> norm_num [loss]
  obtain ⟨B, hB, hb⟩ := Window.duhamel_gain hk hC hL he.1 he.2
  refine ⟨B, hB, ?_⟩
  intro a D d hd f hf Y hY i t ht
  exact (hm D hd hf Y i t ht.1).trans
    (hb _ hf.1.eLpNorm_lt_top (fun u => ‖Y u‖ₑ) (h D hd hf hY) t ht)

theorem weighted_memLp (hY : D.Solves d f Y) (hk : 0 < k) :
    MemLp (fun t : ℝ => t ^ (1/2:ℝ) • Y t) ⊤ (volume.restrict (Ioc 0 k)) := by
  obtain ⟨M, _, hM⟩ := hY.bound k hk
  have hm : Measurable (fun t : ℝ => t ^ (1/2:ℝ)) := by fun_prop
  refine memLp_top_of_bound (hm.stronglyMeasurable.smul hY.meas).aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht.1 _).le]
  exact hM t ht

theorem lintegral_lt_top (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (j : Bool) (i : Fin 2) (ht : 0 < t) :
    (∫⁻ r in Ioo 0 t, ‖D.kernel d j i t r (Y r)‖ₑ) < ⊤ := by
  obtain ⟨_, _, h⟩ := absolute_bound D.stokes D.helmholtz D.lower D.upper ht j
  exact lt_of_le_of_lt (le_add_left le_rfl)
    ((h D hd hf hY i t ⟨ht, le_rfl⟩).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top))

theorem reconstruct_bound (hs : Stokes K T) (hp : Helmholtz K P) (hq : 1 < q) (hq' : q ≤ 2)
    (hk : 0 < k) (j : Bool) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ} (D : Inputs K T P a q) {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) q f → ∀ {Y}, D.Solves d f Y →
      ∀ i : Fin 2, ∀ t ∈ Ioc 0 k, ‖D.reconstruct d f Y j i t‖ₑ ≤
        ENNReal.ofReal (L * t ^ (-loss j)) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨L, hL, h⟩ := absolute_bound hs hp hq hq' hk j
  refine ⟨L, hL, ?_⟩
  intro a D d hd f hf Y hY i t ht
  refine le_trans ?_ (h D hd hf hY i t ht)
  exact (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_integral_le_lintegral_eNorm _))

theorem reconstruct_weighted (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (hk : 0 < k) (j : Bool) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ i : Fin 2, ∀ t ∈ Ioc 0 k,
      ENNReal.ofReal (t ^ loss j) * ‖D.reconstruct d f Y j i t‖ₑ ≤ M := by
  obtain ⟨L, hL, h⟩ := reconstruct_bound D.stokes D.helmholtz D.lower D.upper hk j
  refine ⟨ENNReal.ofReal L * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top, ?_⟩
  intro i t ht
  refine (mul_le_mul_right (h D hd hf hY i t ht) _).trans_eq ?_
  have hp := Real.rpow_pos_of_pos ht.1 (loss j)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, Real.rpow_neg ht.1.le,
    mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]

theorem integrable (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (j : Bool) (i : Fin 2) (ht : 0 < t) :
    IntegrableOn (fun r => D.kernel d j i t r (Y r)) (Ioo 0 t) :=
  ⟨((D.action hd j i).slice hY.meas t).aestronglyMeasurable,
    D.lintegral_lt_top hd hf hY j i ht⟩

theorem norm_integrable (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (j : Bool) (i : Fin 2) (ht : 0 < t) :
    IntegrableOn (fun r => ‖D.kernel d j i t r (Y r)‖) (Ioo 0 t) :=
  (D.integrable hd hf hY j i ht).norm

theorem reconstruct_meas (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (j : Bool) (i : Fin 2) :
    StronglyMeasurable (D.reconstruct d f Y j i) :=
  (D.orbit j i f hf).add ((D.action hd j i).integral hY.meas)

/-- Test the reconstruction by any continuous linear functional on the
fixed L^q space. This includes the pairing with a dual L^q' datum. -/
theorem tested (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (j : Bool) (i : Fin 2) (ht : 0 < t)
    (L : X (exterior K a) q →L[ℝ] ℝ) :
    IntegrableOn (fun r => d r * L (D.op j i (t-r) (Y r))) (Ioo 0 t) ∧
    L (D.reconstruct d f Y j i t) = L (free K T a q j i f t) +
      ∫ r in Ioo 0 t, d r * L (D.op j i (t-r) (Y r)) := by
  have hi := D.integrable hd hf hY j i ht
  have he (r : ℝ) : L (D.kernel d j i t r (Y r)) = d r * L (D.op j i (t-r) (Y r)) :=
    map_smul L (d r) _
  simp_rw [← he]
  exact ⟨L.integrable_comp hi, by rw [reconstruct, map_add, L.integral_comp_comm hi]⟩

/-- Apply the Banach-space solver, including uniqueness. -/
theorem exists_unique (hd : Drift d) (hf : Good (exterior K a) q f) :
    ∃ Y, D.Solves d f Y ∧ ∀ Z, D.Solves d f Z → EqOn Y Z (Ioi 0) :=
  D.solve (VolterraSolve.solve _) hd hf

/-- The fixed-domain output for the low-exponent bridge. All formulas and
integrability conclusions hold at every positive time. -/
theorem construct (hd : Drift d) (hf : Good (exterior K a) q f) :
    ∃ Y : ℝ → X (exterior K a) q, D.Solves d f Y ∧
      (∀ Z, D.Solves d f Z → EqOn Y Z (Ioi 0)) ∧
      (∀ k : ℝ, 0 < k → MemLp (fun t : ℝ => t ^ (1/2:ℝ) • Y t) ⊤ (volume.restrict (Ioc 0 k))) ∧
      (∀ t : ℝ, 0 < t → Y t = D.reconstruct d f Y true 0 t) ∧
      ∀ j i, StronglyMeasurable (D.reconstruct d f Y j i) ∧
        ∀ t : ℝ, 0 < t → IntegrableOn (fun r => D.kernel d j i t r (Y r)) (Ioo 0 t) ∧
          IntegrableOn (fun r => ‖D.kernel d j i t r (Y r)‖) (Ioo 0 t) := by
  obtain ⟨Y, hY, hu⟩ := D.exists_unique hd hf
  exact ⟨Y, hY, hu, fun _ hk => D.weighted_memLp hY hk, fun _ ht => D.first_eq hY ht,
    fun j i => ⟨D.reconstruct_meas hd hf hY j i, fun _ ht =>
      ⟨D.integrable hd hf hY j i ht, D.norm_integrable hd hf hY j i ht⟩⟩⟩

/-- Raw-field form of the test identity at exponent q. Stokes still uses
lag time here, and the input to P is the canonical L^q representative. -/
theorem tested_q (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (j : Bool) (i : Fin 2) (ht : 0 < t) :
    Tested (exterior K a) (ENNReal.ofReal (Real.conjExponent q)) t
      (D.reconstruct d f Y j i t) (component j i (T.forward a 0 t 0 f)) d
      (fun r => component j i (T.forward a 0 (t-r) 0 (P a (Y r)))) := by
  intro g hg _
  have hc := Real.HolderConjugate.conjExponent D.lower
  let := hc.ennrealOfReal
  let := exponent_fact hc.symm.lt
  let L : X (exterior K a) q →L[ℝ] ℝ := ((innerSL ℝ (E := Vec)).lpPairing
    (dx (exterior K a)) (ENNReal.ofReal q) (ENNReal.ofReal (Real.conjExponent q))).flip
      (hg.toLp g)
  have hL (x : X (exterior K a) q) (v : Field) (hv : ⇑x =ᵐ[dx (exterior K a)] v) :
      L x = pairing (exterior K a) v g := by
    unfold L
    rw [ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hv, hg.coeFn_toLp] with y hy hy'
    rw [hy, hy']
    rfl
  have he : (fun r => d r * L (D.op j i (t-r) (Y r))) =ᵐ[volume.restrict (Ioo 0 t)]
      fun r => d r * pairing (exterior K a)
        (component j i (T.forward a 0 (t-r) 0 (P a (Y r)))) g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [hL _ _ (D.op_ae (sub_pos.mpr hr.2) j i (Y r))]
  obtain ⟨hi, hv⟩ := D.tested hd hf hY j i ht L
  rw [hL _ _ ae_eq_rfl, hL _ _ (free_ae D.stokes D.lower D.upper D.scale hf ht j i),
    integral_congr_ae he] at hv
  exact ⟨hi.integrable.congr he, hv⟩

/-- A particular choice of Y, defined without selecting a witness for
existence. This is the Neumann series for the projected first derivative. -/
def solution (d : Speed) (f : Field) : ℝ → X (exterior K a) q :=
  VolterraSolve.series (D.kernel d true 0) (free K T a q true 0 f)

/-- At positive times this choice is a convergent series. In particular
the totalized sum cannot silently take a default value there. -/
theorem solution_spec (hd : Drift d) (hf : Good (exterior K a) q f) :
    D.Solves d f (D.solution d f) ∧ ∀ t : ℝ, 0 < t →
      HasSum (fun n => VolterraSolve.term (D.kernel d true 0)
        (free K T a q true 0 f) n t) (D.solution d f t) := by
  obtain ⟨C, hC, h⟩ := D.kernel_bound hd true
  obtain ⟨F, hF, h'⟩ := stokes_bound D.stokes D.lower D.upper true
  have hK : VolterraSolve.KernelBound (D.kernel d true 0) (C+F) := by
    intro t r hr x
    have ht := sub_pos.mpr hr.2
    exact (h 0 t r hr x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hF.le) (by positivity)) (norm_nonneg _))
  have hg (t : ℝ) (ht : 0 < t) : ‖free K T a q true 0 f t‖ₑ ≤
      ENNReal.ofReal ((C+F) * t ^ (-(1/2:ℝ))) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (free_ae D.stokes D.lower D.upper D.scale hf ht true 0)]
    exact (h' a D.scale 0 t ht f hf).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (by positivity))) _)
  have hm := D.orbit true 0 f hf
  have hA := D.action hd true 0
  exact ⟨VolterraSolve.series_solution (add_pos hC hF) hf.1.eLpNorm_lt_top hA hK hm hg,
    fun _ ht => (VolterraSolve.term_summable (add_pos hC hF)
      hf.1.eLpNorm_lt_top hA hK hm hg ht).hasSum⟩

theorem eq_solution (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) : EqOn Y (D.solution d f) (Ioi 0) := by
  obtain ⟨_, _, hu⟩ := D.exists_unique hd hf
  exact (hu _ hY).symm.trans (hu _ (D.solution_spec hd hf).1)

/-- Integrability also holds in the output time on each finite window,
including the singular endpoint for either derivative. -/
theorem reconstruct_time_integrable (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (j : Bool) (i : Fin 2) (hk : 0 < k) :
    IntegrableOn (D.reconstruct d f Y j i) (Ioo 0 k) := by
  obtain ⟨L, hL, h⟩ := reconstruct_bound D.stokes D.helmholtz D.lower D.upper hk j
  refine ⟨(D.reconstruct_meas hd hf hY j i).aestronglyMeasurable, ?_⟩
  let B := eLpNorm f (ENNReal.ofReal q) (dx (exterior K a))
  have hb : B < ⊤ := hf.1.eLpNorm_lt_top
  have he : -1 < -loss j := by cases j <;> norm_num [loss]
  change (∫⁻ t in Ioo 0 k, ‖D.reconstruct d f Y j i t‖ₑ) < ⊤
  refine lt_of_le_of_lt (b := ∫⁻ t in Ioo 0 k,
    ENNReal.ofReal L * ENNReal.ofReal (t ^ (-loss j)) * B) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← ENNReal.ofReal_mul hL.le]
    exact h D hd hf hY i t ⟨ht.1, ht.2.le⟩
  · rw [lintegral_mul_const' _ _ hb.ne, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Window.lintegral_power hk he]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hb

theorem solution_time_integrable (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (hk : 0 < k) : IntegrableOn Y (Ioo 0 k) := by
  apply (D.reconstruct_time_integrable hd hf hY true 0 hk).integrable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (D.first_eq hY ht.1).symm

end Inputs

end Finn.VolterraSpace
