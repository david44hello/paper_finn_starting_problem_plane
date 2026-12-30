-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Window
public import Finn.TimeScale
public import Finn.Dilation
public import Finn.SpatialScale
public import Finn.LinearApply

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FixedDomain

open Finn.Window

def pull {V : Type} (a : ℝ) (u : Plane → V) (y : Plane) := u (a • y)

def factor (a j : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (a ^ (j - 2 * (r⁻¹).toReal))

def result (j : Bool) (Ω : Set Plane) (r : ℝ≥0∞) (u : Field) : ℝ≥0∞ :=
  if j then tensorNorm Ω (grad u) r else eLpNorm u r (dx Ω)

def order (j : Bool) : ℝ := if j then 1 else 0

/-- Data for the Stokes semigroup on the single domain outside K. -/
abbrev Semigroup := ℝ → Field → Field

def Smoothing (K : Set Plane) (S : Semigroup)
    (j : Bool) (q : ℝ) (r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ > 0, ∀ f : Field,
    MemLp f (ENNReal.ofReal q) (dx Kᶜ) → Solenoidal Kᶜ f →
    result j Kᶜ r (S τ f) ≤
      ENNReal.ofReal (C * decay τ q r (loss j)) * eLpNorm f (ENNReal.ofReal q) (dx Kᶜ)

/-- The ranges of the fixed exterior domain estimates (4) used in Lemma 2.
The input velocities have zero normal trace in the weak sense. -/
def DanShibata (K : Set Plane) (S : Semigroup) : Prop :=
  (∀ j q, 1 < q → ∀ r : ℝ, q ≤ r → r ≤ 2 → Smoothing K S j q (ENNReal.ofReal r)) ∧
  (∀ q : ℝ, 2 < q → Smoothing K S false q ⊤)

def StokesScaling (K : Set Plane) (T : Evolution) (S : Semigroup) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ s t : ℝ, s < t → ∀ q : ℝ, 1 < q → ∀ f : Field,
    MemLp f (ENNReal.ofReal q) (dx (exterior K a)) → Solenoidal (exterior K a) f →
      EqOn (pull a (T.forward a 0 t s f)) (S ((t-s)/a^2) (pull a f)) Kᶜ

def ProjectionBound (K : Set Plane) (Q : Field → Field) : Prop :=
  ∀ p : ℝ, 1 < p → ∃ D : ℝ, 0 < D ∧ ∀ f : Field, MemLp f (ENNReal.ofReal p) (dx Kᶜ) →
    eLpNorm (Q f) (ENNReal.ofReal p) (dx Kᶜ) ≤
      ENNReal.ofReal D * eLpNorm f (ENNReal.ofReal p) (dx Kᶜ)

def ProjectionScaling (K : Set Plane) (P : Projection) (Q : Field → Field) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ p : ℝ, 1 < p → ∀ f : Field,
    MemLp f (ENNReal.ofReal p) (dx (exterior K a)) →
      Solenoidal (exterior K a) (P a f) ∧ pull a (P a f) =ᵐ[dx Kᶜ] Q (pull a f)

variable {K : Set Plane} {T : Evolution} {S : Semigroup} {a : ℝ}

/-- Change of variables lemmas used below. -/
def NormScaling (K : Set Plane) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (V : Type) [NormedAddCommGroup V] (u : Plane → V) (p : ℝ≥0∞),
    eLpNorm (pull a u) p (dx Kᶜ) = factor a 0 p * eLpNorm u p (dx (exterior K a))

def DirectionScaling : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (u : Field) (i : Fin 2) (x : Plane),
    Dx i (pull a u) x = a • Dx i u (a • x)

def NormalScaling (K : Set Plane) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ u : Field, Solenoidal (exterior K a) u → Solenoidal Kᶜ (pull a u)

theorem factor_pos (ha : 0 < a) (j : ℝ) (r : ℝ≥0∞) : 0 < factor a j r :=
  ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)

theorem pull_memLp (hn : NormScaling K) (ha : 0 < a) {u : Field} {q : ℝ} (hq : 1 < q)
    (hu : MemLp u (ENNReal.ofReal q) (dx (exterior K a))) :
    MemLp (pull a u) (ENNReal.ofReal q) (dx Kᶜ) := by
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)), hn a ha]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top

theorem result_scale (hn : NormScaling K) (hd : DirectionScaling) (ha : 0 < a)
    (u : Field) (r : ℝ≥0∞) (j : Bool) :
    result j Kᶜ r (pull a u) = factor a (order j) r * result j (exterior K a) r u := by
  cases j
  · exact hn a ha Vec u r
  · have hgrad : (fun x => matrixSize (grad (pull a u) x)) =
        a • pull a (fun y => matrixSize (grad u y)) := by
      funext x
      have h : grad (pull a u) x = a • grad u (a • x) :=
        funext fun i => hd a ha u i x
      rw [h, LinearApply.matrixSize_smul _ ha.le]
      rfl
    simp only [result, tensorNorm, ite_true, order, hgrad, eLpNorm_const_smul,
      Real.eNorm_of_nonneg ha.le, hn a ha, ← mul_assoc]
    apply congrArg (· * _)
    unfold factor
    rw [← ENNReal.ofReal_mul ha.le, sub_eq_add_neg, zero_add, sub_eq_add_neg,
      Real.rpow_add ha, Real.rpow_one]

theorem result_congr (hK : Body K) {u v : Field} (he : EqOn u v Kᶜ) (r : ℝ≥0∞)
    (j : Bool) : result j Kᶜ r u = result j Kᶜ r v := by
  have ho := hK.2.2.1.isClosed.isOpen_compl
  have hm := ae_restrict_mem (μ := volume) ho.measurableSet
  cases j
  · exact eLpNorm_congr_ae (hm.mono fun _ hy => he hy)
  · refine eLpNorm_congr_ae ?_
    filter_upwards [hm] with y hy
    have heq : u =ᶠ[𝓝 y] v := by
      filter_upwards [ho.mem_nhds hy] with x hx
      exact he hx
    change matrixSize (grad u y) = matrixSize (grad v y)
    unfold grad Dx
    rw [heq.fderiv_eq]

theorem scale_estimate (hK : Body K) (hn : NormScaling K) (hd : DirectionScaling)
    (hν : NormalScaling K) (hc : StokesScaling K T S) {q : ℝ} (hq : 1 < q)
    {r : ℝ≥0∞} {j : Bool} (hS : Smoothing K S j q r) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t : ℝ, s < t → ∀ f : Field,
      MemLp f (ENNReal.ofReal q) (dx (exterior K a)) → Solenoidal (exterior K a) f →
      result j (exterior K a) r (T.forward a 0 t s f) ≤
        ENNReal.ofReal (C * decay (t-s) q r (loss j)) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨C,hC,h⟩ := hS
  refine ⟨C,hC,?_⟩
  intro a ha s t hst f hf hsol
  have ht := sub_pos.mpr hst
  have hs := h ((t-s)/a^2) (div_pos ht (pow_pos ha.1 2)) _
    (pull_memLp hn ha.1 hq hf) (hν a ha.1 f hsol)
  have hj : loss j = order j / 2 := by cases j <;> norm_num [loss,order]
  have he := result_congr hK (hc a ha s t hst q hq f hf hsol) r j
  rw [← he, result_scale hn hd ha.1, hn a ha.1, ← mul_assoc] at hs
  have hfactor := TimeScale.scale_factor ha.1 ht q hq r (order j) C hC.le
  rw [← hj] at hfactor
  have heq : ENNReal.ofReal (C * decay ((t-s)/a^2) q r (loss j)) *
      factor a 0 (ENNReal.ofReal q) = factor a (order j) r *
      ENNReal.ofReal (C * decay (t-s) q r (loss j)) := by
    simpa [factor, sub_eq_add_neg, neg_mul] using hfactor
  rw [heq, mul_assoc] at hs
  exact (ENNReal.mul_le_mul_iff_right (factor_pos ha.1 _ _).ne' ENNReal.ofReal_ne_top).mp hs

theorem stokes (hK : Body K) (hn : NormScaling K) (hd : DirectionScaling)
    (hν : NormalScaling K) (hc : StokesScaling K T S) (hS : DanShibata K S) :
    Stokes K T := by
  constructor
  · intro j q hq r hr h2
    exact scale_estimate hK hn hd hν hc hq (hS.1 j q hq r hr h2)
  · intro q hq
    exact scale_estimate hK hn hd hν hc (one_lt_two.trans hq) (hS.2 q hq)

theorem helmholtz {P : Projection} {Q : Field → Field} (hn : NormScaling K)
    (hc : ProjectionScaling K P Q) (hQ : ProjectionBound K Q) : Helmholtz K P := by
  intro p hp
  obtain ⟨D,hD,h⟩ := hQ p hp
  refine ⟨D,hD,?_⟩
  intro a ha f hf
  obtain ⟨hsol,heq⟩ := hc a ha p hp f hf
  have hu := h _ (pull_memLp hn ha.1 hp hf)
  rw [← eLpNorm_congr_ae heq, hn a ha.1, hn a ha.1, mul_left_comm (ENNReal.ofReal D)] at hu
  have hnorm := (ENNReal.mul_le_mul_iff_right (factor_pos ha.1 _ _).ne' ENNReal.ofReal_ne_top).mp hu
  exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp))).mpr
    (hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)),hsol,hnorm⟩

theorem normScaling (K : Set Plane) : NormScaling K := by
  intro a ha V _ u p
  unfold pull
  simpa [factor, sub_eq_add_neg, neg_mul] using Dilation.dilation_norm K ha u p

theorem directionScaling : DirectionScaling := fun _ ha u i x =>
  SpatialScale.derivative_dilate u ha i x

theorem normalScaling (hK : Body K) : NormalScaling K := fun _ ha u hu =>
  SpatialScale.solenoidal_dilate K hK u ha hu

theorem uniform_stokes (hK : Body K) (hc : StokesScaling K T S) (hS : DanShibata K S) :
    Stokes K T := stokes hK (normScaling K) directionScaling (normalScaling hK) hc hS

theorem uniform_projection {P : Projection} {Q : Field → Field}
    (hc : ProjectionScaling K P Q) (hQ : ProjectionBound K Q) : Helmholtz K P :=
  helmholtz (normScaling K) hc hQ

end Finn.FixedDomain
