-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraTopOperator
public import Finn.VolterraTopBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraTop
open Window

/-! The q > 2 velocity construction on a fixed exterior domain. The
coefficient d includes the sign and the shift of the initial time. -/

def Drift (d : Speed) : Prop := Measurable d ∧ ∀ r, ‖d r‖ ≤ 1

theorem signed_drift {h : Speed} (hh : MeasurableSpeed h) (b : Bool) (s : ℝ) :
    Drift (fun r => signedSpeed b h (s+r)) := by
  constructor
  · have hm : Measurable (fun r : ℝ => s+r) := measurable_const.add measurable_id
    cases b
    · exact (hh.1.comp hm).neg
    · exact hh.1.comp hm.neg
  · intro r
    apply ENNReal.ofReal_le_one.mp
    rw [ofReal_norm]
    exact signedSpeed_le hh b _

/-- The orbit assumptions refer to the zero-drift operators only. In
particular no measurability of a family of solutions with drift is assumed. -/
structure Inputs (K : Set Plane) (T : Evolution) (P : Projection) (a q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] : Prop where
  scale : a ∈ Ioc (0 : ℝ) (1/4)
  high : 2 < q
  laws : Laws K T P
  orbit : ∀ f, Good (exterior K a) q f → StronglyMeasurable (free K T a q f)
  columns : ∀ x, StronglyMeasurable (fun p : ℝ × ℝ => columnOp K T a q p.1 p.2 x)

variable {K : Set Plane} {T : Evolution} {P : Projection}
  {a q t s k : ℝ} {f : Field} {d : Speed}

namespace Laws

theorem operator_bounds (H : Laws K T P) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4),
      (∀ f, Good (exterior K a) q f → ∀ t : ℝ, 0 < t →
        ‖free K T a q f t‖ₑ ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a))) ∧
      (∀ t s : ℝ, s < t → ∀ x : X (exterior K a) q,
        ‖columnOp K T a q t s x‖ ≤ C * (t-s) ^ (-(1/2:ℝ)) * ‖x‖) := by
  let := exponent_fact (by linarith : 1 < q)
  obtain ⟨C, hC, h⟩ := H.diagonal hq
  refine ⟨C, hC, ?_⟩
  intro a ha
  constructor
  · intro f hf t ht
    rw [Lp.eNorm_def, eLpNorm_congr_ae (H.free_ae hq ha hf ht)]
    exact (h a ha 0 t ht f hf.1).1 hf.2
  · intro t s ht x
    have hτ := sub_pos.mpr ht
    rw [Lp.norm_def, eLpNorm_congr_ae (H.column_ae hq ha ht (x := x) EventuallyEq.rfl),
      Lp.norm_def]
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top x)) (h a ha s t ht x (Lp.memLp x)).2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'

end Laws

namespace Inputs

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)

theorem bounded (D : Inputs K T P a q) (t s : ℝ) : IsBoundedLinearMap ℝ (columnOp K T a q t s) := by
  by_cases ht : s < t
  · obtain ⟨_, _, h⟩ := D.laws.operator_bounds D.high
    exact (D.laws.column_linear D.high D.scale ht).with_bound _ ((h a D.scale).2 t s ht)
  · have he : columnOp K T a q t s = fun _ => 0 := funext fun _ => ite_eq_right ht
    rw [he]
    exact IsBoundedLinearMap.zero

def op (t s : ℝ) : X (exterior K a) q →L[ℝ] X (exterior K a) q :=
  (D.bounded t s).toContinuousLinearMap _

theorem op_ae (ht : s < t) {x : X (exterior K a) q}
    (hx : ⇑x =ᵐ[dx (exterior K a)] f) :
    ⇑(D.op t s x) =ᵐ[dx (exterior K a)] T.divergence a 0 t s (column f) :=
  D.laws.column_ae D.high D.scale ht hx

theorem op_bound (H : Laws K T P) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ} (D : Inputs K T P a q), ∀ t s : ℝ, s < t →
      ‖D.op t s‖ ≤ C * (t-s) ^ (-(1/2:ℝ)) := by
  obtain ⟨C, hC, h⟩ := H.operator_bounds hq
  refine ⟨C, hC, ?_⟩
  intro a D t s ht
  have := sub_pos.mpr ht
  exact (D.op t s).opNorm_le_bound (by positivity) ((h a D.scale).2 t s ht)

def kernel (d : Speed) (t r : ℝ) : X (exterior K a) q →L[ℝ] X (exterior K a) q :=
  d r • D.op t r

theorem kernel_apply (d : Speed) (t r : ℝ) (x : X (exterior K a) q) :
    D.kernel d t r x = d r • D.op t r x := rfl

theorem action (hd : Drift d) : VolterraSolve.Action (D.kernel d) :=
  fun x => (hd.1.comp measurable_snd).stronglyMeasurable.smul (D.columns x)

abbrev Solves (d : Speed) (f : Field) (v : ℝ → X (exterior K a) q) :=
  VolterraSolve.Solution (D.kernel d) (free K T a q f) v

theorem kernel_bound (hd : Drift d) {C : ℝ}
    (h : ∀ t s : ℝ, s < t → ∀ x : X (exterior K a) q,
      ‖columnOp K T a q t s x‖ ≤ C * (t-s) ^ (-(1/2:ℝ)) * ‖x‖) :
    VolterraSolve.KernelBound (D.kernel d) C := by
  intro t r hr x
  rw [kernel_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hd.2 r)).trans (h t r hr.2 x)

/-- A concrete choice of velocity, using the original, unweighted kernel. -/
def solution (d : Speed) (f : Field) : ℝ → X (exterior K a) q :=
  VolterraSolve.series (D.kernel d) (free K T a q f)

theorem solution_spec (hd : Drift d) (hf : Good (exterior K a) q f) :
    D.Solves d f (D.solution d f) ∧ ∀ t : ℝ, 0 < t →
      HasSum (fun n => VolterraSolve.term (D.kernel d) (free K T a q f) n t)
        (D.solution d f t) ∧
      ∀ n, IntegrableOn (fun u => D.kernel d t u
        (VolterraSolve.term (D.kernel d) (free K T a q f) n u)) (Ioo 0 t) := by
  obtain ⟨_, hC, h⟩ := D.laws.operator_bounds D.high
  exact bounded_series hC hf.1.eLpNorm_lt_top (D.action hd)
    (D.kernel_bound hd (h a D.scale).2) (D.orbit _ hf) ((h a D.scale).1 _ hf)

/-- Uniformity is over both the obstacle scale and the measurable drift.
The identity, Bochner integrability, and uniqueness hold on the whole
positive half-line, even for a bound requested on a short interval. -/
theorem solve_uniform (H : Laws K T P) (hq : 2 < q) (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ} (D : Inputs K T P a q) {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) q f →
      ∃ v, D.Solves d f v ∧ (∀ t ∈ Ioc 0 k, ‖v t‖ₑ ≤ ENNReal.ofReal L *
        eLpNorm f (ENNReal.ofReal q) (dx (exterior K a))) ∧
        ∀ w, D.Solves d f w → EqOn v w (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := H.operator_bounds hq
  obtain ⟨L, hl, hL⟩ := bounded_datum.{0} hk hC
  refine ⟨L, hl, ?_⟩
  intro a D d hd f hf
  exact hL _ _ _ _ hf.1.eLpNorm_lt_top (D.action hd) (D.kernel_bound hd (h a D.scale).2)
    (D.orbit f hf) ((h a D.scale).1 f hf)

theorem solve (hd : Drift d) (hf : Good (exterior K a) q f) :
    ∃ v, D.Solves d f v ∧ ∀ w, D.Solves d f w → EqOn v w (Ioi 0) := by
  obtain ⟨_, _, h⟩ := solve_uniform D.laws D.high one_pos
  obtain ⟨v, hv, _, hu⟩ := h D hd hf
  exact ⟨v, hv, hu⟩

theorem solution_bound (H : Laws K T P) (hq : 2 < q) (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ} (D : Inputs K T P a q) {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) q f → ∀ {v}, D.Solves d f v →
      ∀ t ∈ Ioc 0 k, ‖v t‖ₑ ≤ ENNReal.ofReal L *
        eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨L, hl, h⟩ := solve_uniform H hq hk
  refine ⟨L, hl, ?_⟩
  intro a D d hd f hf v hv t ht
  obtain ⟨w, _, hw, hu⟩ := h D hd hf
  rw [← hu v hv ht.1]
  exact hw t ht

variable {v : ℝ → X (exterior K a) q}

theorem eq_solution (hd : Drift d) (hf : Good (exterior K a) q f) (hv : D.Solves d f v) :
    EqOn v (D.solution d f) (Ioi 0) := by
  obtain ⟨_, _, hu⟩ := D.solve hd hf
  exact (hu _ hv).symm.trans (hu _ (D.solution_spec hd hf).1)

theorem time_integrable (hd : Drift d) (hf : Good (exterior K a) q f) (hv : D.Solves d f v)
    (hk : 0 < k) : IntegrableOn v (Ioo 0 k) := by
  obtain ⟨L, _, h⟩ := solution_bound D.laws D.high hk
  refine ⟨hv.meas.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ =>
    ENNReal.ofReal L * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a))) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact h D hd hf hv t ⟨ht.1, ht.2.le⟩
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top) measure_Ioo_lt_top

theorem weighted (hv : D.Solves d f v) (hk : 0 < k) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Ioc 0 k, ENNReal.ofReal (t ^ (1/2:ℝ)) *
      eLpNorm (v t) (ENNReal.ofReal q) (dx (exterior K a)) ≤ M := by
  obtain ⟨M, _, h⟩ := hv.bound k hk
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, ?_⟩
  intro t ht
  have ht' := ht.1
  rw [← Lp.eNorm_def, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h t ht)

end Inputs
end Finn.VolterraTop
