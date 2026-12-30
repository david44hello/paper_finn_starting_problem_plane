-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ClassicalOff
public import Finn.ClassicalDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesLp

open Window VolterraSpace ClassicalData FixedDomain

/-! A fixed projected velocity extends strongly from the Hilbert space.
Use L² symmetry on truncated data and tests. Above two the infinity
estimate identifies the prescribed output and Fatou recovers its Lᵖ norm. -/

variable {Ω : Set Plane} {q p : ℝ} {S : Field → Field} {C : ℝ≥0∞}

def Subtractive (Ω : Set Plane) (q : ℝ) (S : Field → Field) : Prop :=
  ∀ f g, MemLp f (ENNReal.ofReal q) (dx Ω) → MemLp g (ENNReal.ofReal q) (dx Ω) →
    S (f-g) =ᵐ[dx Ω] S f - S g

def Bound (Ω : Set Plane) (q : ℝ) (r : ℝ≥0∞) (S : Field → Field) (C : ℝ≥0∞) : Prop :=
  ∀ f, MemLp f (ENNReal.ofReal q) (dx Ω) →
    eLpNorm (S f) r (dx Ω) ≤ C * eLpNorm f (ENNReal.ofReal q) (dx Ω)

private theorem images {r : ℝ≥0∞} (hc : C < ⊤) (hb : Bound Ω q r S C)
    (hs : Subtractive Ω q S) {f : Field} {u : ℕ → Field}
    (hf : MemLp f (ENNReal.ofReal q) (dx Ω)) (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q) (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (u n - f) (ENNReal.ofReal q) (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (S (u n) - S f) r (dx Ω)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul hl (Or.inr hc.ne)
  rw [mul_zero] at h
  refine tendsto_const_nhds.squeeze h (fun _ => zero_le) fun n => ?_
  rw [← eLpNorm_congr_ae (hs _ _ (hu n) hf)]
  exact hb _ ((hu n).sub hf)

private theorem member {r : ℝ≥0∞} (hr : r ≠ 0) (hc : C < ⊤) (hb : Bound Ω q r S C)
    {f : Field} (hf : MemLp f (ENNReal.ofReal q) (dx Ω)) : MemLp (S f) r (dx Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero hr).mpr ((hb _ hf).trans_lt
    (ENNReal.mul_lt_top hc hf.eLpNorm_lt_top))

private theorem extend (hq : 0 < q) (hc : C < ⊤)
    (hb : Bound Ω q (ENNReal.ofReal q) S C) (hs : Subtractive Ω q S) :
    Extends Ω (ENNReal.ofReal q) S := by
  intro f hf
  obtain ⟨u,hu₂,hu,hl,_⟩ := DuhamelOff.test_truncations hq hf 2
  exact ⟨member (ENNReal.ofReal_pos.mpr hq).ne' hc hb hf,u,
    fun n => ⟨hu n,hu₂ n⟩,hl,images hc hb hs hf hu hl⟩

/-- Norm estimate on the intersection. We do not yet assume that the
output is in Lᵠ. Only integrability of the scalar pairing is used. -/
private theorem on_two (hp : q.HolderConjugate p) (hc : C < ⊤)
    (hb : Bound Ω p (ENNReal.ofReal p) S C) (hs : Subtractive Ω p S)
    (he : ∀ f g, MemLp f 2 (dx Ω) → MemLp g 2 (dx Ω) → pairing Ω (S f) g = pairing Ω f (S g))
    {f : Field} (hf : MemLp f (ENNReal.ofReal q) (dx Ω)) (hf₂ : MemLp f 2 (dx Ω))
    (hm : AEStronglyMeasurable (S f) (dx Ω)) :
    eLpNorm (S f) (ENNReal.ofReal q) (dx Ω) ≤ C * eLpNorm f (ENNReal.ofReal q) (dx Ω) := by
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  apply norm_le_of_test hp hm
  intro g hg hi
  obtain ⟨z,hz₂,hz,hl,hp'⟩ := DuhamelOff.test_truncations hp.symm.pos hg 2
  have mem := fun {w} (hw : MemLp w (ENNReal.ofReal p) (dx Ω)) =>
    member (ENNReal.ofReal_pos.mpr hp.symm.pos).ne' hc hb hw
  have ht := ClassicalDiagonal.pairing_limit hp hf (mem hg) (fun _ => hf)
    (fun n => mem (hz n)) (by simp) (images hc hb hs hg hz hl)
  have eq := tendsto_nhds_unique ((hp' _ hi).2.congr fun n => he _ _ hf₂ (hz₂ n)) ht
  change ‖pairing Ω (S f) g‖ₑ ≤ _
  rw [eq,mul_comm C,mul_assoc]
  exact (pairing_le hp hf (mem hg).eLpNorm_lt_top).trans (mul_le_mul_right (hb _ hg) _)

/-- Use the prescribed Lᵠ to L∞ control for convergence in measure.
On a subsequence, lower semicontinuity supplies the missing Lᵠ bound. -/
private theorem high (hp : q.HolderConjugate p) (hc : C < ⊤)
    (hb : Bound Ω p (ENNReal.ofReal p) S C) (hs : Subtractive Ω p S)
    (he : ∀ f g, MemLp f 2 (dx Ω) → MemLp g 2 (dx Ω) → pairing Ω (S f) g = pairing Ω f (S g))
    {B : ℝ≥0∞} (hB : B < ⊤) (ht : Bound Ω q ⊤ S B) (hv : Subtractive Ω q S) :
    Bound Ω q (ENNReal.ofReal q) S C := by
  intro f hf
  obtain ⟨u,hu₂,hu,hl,_⟩ := DuhamelOff.test_truncations hp.pos hf 2
  have hm := fun {v} (h : MemLp v (ENNReal.ofReal q) (dx Ω)) =>
    (member ENNReal.top_ne_zero hB ht h).aestronglyMeasurable
  have hconv := images hB ht hv hf hu hl
  obtain ⟨n,hn,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm ENNReal.top_ne_zero hconv).exists_seq_tendsto_ae
  have hlim := ENNReal.Tendsto.const_mul (a := C)
    ((hl.comp hn.tendsto_atTop).add
      (tendsto_const_nhds (x := eLpNorm f (ENNReal.ofReal q) (dx Ω)))) (Or.inr hc.ne)
  rw [zero_add] at hlim
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal q)
    (fun j => hm (hu (n j))) _ (hm hf) ha).trans
      ((liminf_le_liminf (Eventually.of_forall fun j => ?_)).trans_eq hlim.liminf_eq)
  refine (on_two hp hc hb hs he (hu (n j)) (hu₂ (n j)) (hm (hu (n j)))).trans ?_
  apply mul_le_mul_right
  simpa only [Function.comp_apply,sub_add_cancel] using eLpNorm_add_le (μ := dx Ω)
    (f := u (n j) - f) (g := f) (exponent_fact hp.lt).out

variable {K : Set Plane} {D : FixedDomain.Data} {a t : ℝ}

theorem estimates (H : BaseVelocity K D) : Stokes K D.raw := by
  refine uniform_stokes H.body ?_ H.estimates
  intro a ha s t _ q _ f _ _ y _
  simp only [pull,Data.raw,Data.stokesAt,inv_smul_smul₀ ha.1.ne']

theorem projection (H : BaseVelocity K D) : Helmholtz K D.projection :=
  uniform_projection (D.projectionScaling H.body H.normal) H.bound

private theorem low (H : BaseVelocity K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (ht : 0 < t) (hq : 1 < q) (hq' : q ≤ 2) :
    Subtractive (exterior K a) q (vel D a t) ∧
      ∃ B : ℝ≥0∞, B < ⊤ ∧ Bound (exterior K a) q (ENNReal.ofReal q) (vel D a t) B := by
  obtain ⟨P,_,hP⟩ := projection H q hq
  obtain ⟨A,_,hA⟩ := stokes_bound (estimates H) hq hq' false
  constructor
  · intro f g hf hg
    have h₀ : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl,zero_le_one⟩⟩
    have h := (ClassicalOff.projectedSub H.low (estimates H) (projection H)
      a ha 0 h₀ 0 t ht q hq hq' f g hf hg).1 false
    simpa only [flow,Bool.false_eq_true,↓reduceIte,Data.raw,neg_sub_neg,sub_zero,vel] using h
  refine ⟨ENNReal.ofReal (A * t ^ (-loss false)) * ENNReal.ofReal P,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,?_⟩
  intro f hf
  obtain ⟨hm,hs,hb⟩ := hP a ha f hf
  have h := hA a ha 0 t ht _ ⟨hm,hs⟩
  rw [mul_assoc]
  simpa only [component,Bool.false_eq_true,↓reduceIte,Data.raw,sub_zero,vel] using
    h.trans (mul_le_mul_right hb _)

theorem extension (H : BaseVelocity K D) (he : Reciprocity K D)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < t) (hq : 1 < q)
    (hsub : 2 < q → Subtractive (exterior K a) q (vel D a t)) :
    Extends (exterior K a) (ENNReal.ofReal q) (vel D a t) := by
  have hpos := zero_lt_one.trans hq
  rcases le_or_gt q 2 with h|h
  · obtain ⟨hs,B,hB,hb⟩ := low H ha ht hq h
    exact extend hpos hB hb hs
  have hp := Real.HolderConjugate.conjExponent hq
  obtain ⟨hs,C,hC,hb⟩ := low H ha ht hp.symm.lt (conj_le_two h.le)
  obtain ⟨P,_,hP⟩ := projection H q hq
  obtain ⟨A,_,hA⟩ := (estimates H).2 q h
  let B := ENNReal.ofReal (A * decay t q ⊤ 0) * ENNReal.ofReal P
  have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine extend hpos hC (high hp hC hb hs (he a ha t ht) hB ?_ (hsub h)) (hsub h)
  intro f hf
  obtain ⟨hm,hn,hl⟩ := hP a ha f hf
  have hu := hA a ha 0 t ht _ hm hn
  unfold B
  rw [mul_assoc]
  simpa only [Data.raw,sub_zero,vel] using hu.trans (mul_le_mul_right hl _)

end Finn.StokesLp
