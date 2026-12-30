-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraRestartBridge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraRestart

open Window VolterraSpace VolterraBridge

/-! The stress estimate needed before composition. At exponent q ≥ 2
the adjoint gradient is needed only at the single exponent q/(q−1).
We obtain this bound from the two derivative reconstructions, then
recover the stress norm by duality on tests with integrable pairing. -/

variable {K : Set Plane} {T : Evolution} {P : Projection}
  {a q k s t : ℝ} {h : Speed} {F : Force}

/-- Qualitative outputs used in the stress propagation argument. -/
def StressOutputs (K : Set Plane) (T : Evolution) : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h →
    ∀ s t : ℝ, s < t → ∀ F : Force,
    let Ω := exterior K a
    MemLp F (ENNReal.ofReal q) (dx Ω) →
      AEStronglyMeasurable (T.divergence a h t s F) (dx Ω) ∧
      Solenoidal Ω (T.divergence a h t s F)

/-- The diagonal estimate actually needs only this measurability. -/
def StressMeasurable (K : Set Plane) (T : Evolution) : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h →
    ∀ s t : ℝ, s < t → ∀ F : Force,
    let Ω := exterior K a
    MemLp F (ENNReal.ofReal q) (dx Ω) →
      AEStronglyMeasurable (T.divergence a h t s F) (dx Ω)

theorem StressOutputs.measurable (ho : StressOutputs K T) : StressMeasurable K T :=
  fun q hq a ha h hh s t ht F hF => (ho q hq a ha h hh s t ht F hF).1

/-- Diagonal low-exponent adjoint gradient bound at every scale. -/
theorem adjoint_diagonal (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (hk : 0 < k) (hq : 1 < q) (hq' : q ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h →
      ∀ s t : ℝ, t-s ∈ Ioc 0 k → ∀ f, Good (exterior K a) q f →
      tensorNorm (exterior K a) (grad (T.adjoint a h t s f)) (ENNReal.ofReal q) ≤
        ENNReal.ofReal (C * (t-s) ^ (-(1/2:ℝ))) *
          eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  let := exponent_fact hq
  obtain ⟨C,hC,hb⟩ := Inputs.reconstruct_bound hs hp hq hq' hk true
  refine ⟨C+C,add_pos hC hC,?_⟩
  intro a ha h hh s t hst f hf
  let D := L.inputs hs hp ha hq hq'
  have hd := signed_drift hh true (-t)
  have hY := (D.solution_spec hd hf).1
  have hcol (i : Fin 2) :
      eLpNorm (Dx i (T.adjoint a h t s f)) (ENNReal.ofReal q) (dx (exterior K a)) ≤
        ENNReal.ofReal (C * (t-s) ^ (-(1/2:ℝ))) *
          eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
    have he := component_eq hK hi hr D hh true (-t) hst.1 hf true i
    simp only [flow, component, ↓reduceIte, neg_neg, show -(-t+(t-s)) = s by ring] at he
    have h := hb D hd hf hY i (t-s) hst
    rw [Lp.eNorm_def, ← eLpNorm_congr_ae he] at h
    exact h
  refine (grad_norm_le _ _ (exponent_fact hq).out).trans ((add_le_add (hcol 0) (hcol 1)).trans ?_)
  have ht := hst.1
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- The q-to-q case of the finite stress estimate with no composition
hypothesis. In particular it can be applied to the initial subinterval
before identifying the two-step evolution. -/
theorem stress_diagonal_of_measurable (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (hd : Duality K T P) (ho : StressMeasurable K T) (hk : 0 < k) (hq : 2 ≤ q) :
    Estimate K (stress T) k q (ENNReal.ofReal q) := by
  have hq₁ := one_lt_two.trans_le hq
  have hqp := Real.HolderConjugate.conjExponent hq₁
  obtain ⟨A,hA,hb⟩ := adjoint_diagonal hK hs hp L hi hr hk hqp.symm.lt (conj_le_two hq)
  obtain ⟨B,hB,hP⟩ := hp _ hqp.symm.lt
  refine ⟨B*A,mul_pos hB hA,?_⟩
  intro a ha h hh s t hst F hF
  have ht := sub_pos.mp hst.1
  let Ω := exterior K a
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  apply norm_le_of_test hqp (ho q hq a ha h hh s t ht F hF)
  intro g hg hint
  obtain ⟨hm,hsol,hpn⟩ := hP a ha g hg
  have hG := hb a ha h hh s t hst (P a g) ⟨hm,hsol⟩
  have hfin := hG.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.eLpNorm_lt_top)
  have hdec : decay (t-s) q (ENNReal.ofReal q) (1/2) = (t-s) ^ (-(1/2:ℝ)) := by
    simp [decay, ENNReal.toReal_ofReal hqp.nonneg]
  change ‖pairing Ω (T.divergence a h t s F) g‖ₑ ≤
    ENNReal.ofReal (B*A * decay (t-s) q (ENNReal.ofReal q) (1/2)) *
      tensorNorm Ω F (ENNReal.ofReal q) * _
  rw [(hd a ha h hh s t ht q hq q le_rfl g hg).2 F hF hint, eNorm_neg, hdec]
  refine (tensor_pairing_le hqp hF hfin).trans
    ((mul_le_mul_right (hG.trans (mul_le_mul_right hpn _)) _).trans ?_)
  rw [mul_assoc B, ENNReal.ofReal_mul hB.le]
  exact le_of_eq (by ac_rfl)

theorem stress_diagonal (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (hd : Duality K T P) (ho : StressOutputs K T) (hk : 0 < k) (hq : 2 ≤ q) :
    Estimate K (stress T) k q (ENNReal.ofReal q) :=
  stress_diagonal_of_measurable hK hs hp L hi hr hd ho.measurable hk hq

/-- L^q membership at a single positive lag. -/
theorem stress_mem_of_measurable (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (hd : Duality K T P) (ho : StressMeasurable K T) (hq : 2 ≤ q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hst : s < t)
    (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    MemLp (T.divergence a h t s F) (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨_,_,hb⟩ := stress_diagonal_of_measurable hK hs hp L hi hr hd ho (sub_pos.mpr hst) hq
  exact (memLp_iff_eLpNorm_of_ne_zero
    (ENNReal.ofReal_pos.mpr (zero_lt_two.trans_le hq)).ne').mpr
    ((hb a ha h hh s t ⟨sub_pos.mpr hst,le_rfl⟩ F hF).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (matrix_memLp hF).eLpNorm_lt_top))

theorem stress_mem (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (hd : Duality K T P) (ho : StressOutputs K T) (hq : 2 ≤ q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hst : s < t)
    (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    MemLp (T.divergence a h t s F) (ENNReal.ofReal q) (dx (exterior K a)) :=
  stress_mem_of_measurable hK hs hp L hi hr hd ho.measurable hq ha hh hst hF

end Finn.VolterraRestart
