-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ClassicalDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Finn.StokesStressBound

open Window FixedDomain ClassicalData ClassicalDiagonal

/-! The projected Stokes velocity on divergences of smooth tensors is
Lipschitz in the tensor norm at each positive lag. We transfer the derivative
to the projected test before estimating the two columns of the difference. -/

variable {Ω K : Set Plane} {D : FixedDomain.Data} {a τ p q : ℝ}

private theorem pairing_sub (hc : q.HolderConjugate p) {u w v : Field}
    (hu : MemLp u (ENNReal.ofReal q) (dx Ω)) (hw : MemLp w (ENNReal.ofReal q) (dx Ω))
    (hv : MemLp v (ENNReal.ofReal p) (dx Ω)) :
    pairing Ω (u - w) v = pairing Ω u v - pairing Ω w v := by
  let := hc.ennrealOfReal
  simp only [pairing, Pi.sub_apply, inner_sub_left]
  exact integral_sub (Finn.Tested.integrable_inner hu hv) (Finn.Tested.integrable_inner hw hv)

/-- Apply the diagonal Dan–Shibata estimate to the Helmholtz projection
of an arbitrary low-exponent test. -/
private theorem gradient_bound (H : Symmetric K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (ht : 0 < τ) (hp : 1 < p) (hp₂ : p ≤ 2) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ g : Field, MemLp g (ENNReal.ofReal p) (dx (exterior K a)) →
      ∀ i, eLpNorm (Dx i (vel D a τ g)) (ENNReal.ofReal p) (dx (exterior K a)) ≤
        B * eLpNorm g (ENNReal.ofReal p) (dx (exterior K a)) := by
  have hscale : StokesScaling K D.raw D.stokes := by
    intro a ha s t _ q _ f _ _ y _
    simp only [pull, Data.raw, Data.stokesAt, inv_smul_smul₀ ha.1.ne']
  obtain ⟨A, _, hS⟩ := VolterraSpace.stokes_bound
    (uniform_stokes H.body hscale H.estimates) hp hp₂ true
  obtain ⟨P, _, hP⟩ := uniform_projection (D.projectionScaling H.body H.normal) H.bound p hp
  refine ⟨ENNReal.ofReal (A * τ ^ (-loss true)) * ENNReal.ofReal P,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro g hg i
  obtain ⟨hm, hs, hb⟩ := hP a ha g hg
  have h := hS a ha i τ ht (D.projection a g) ⟨hm, hs⟩
  rw [mul_assoc]
  simpa only [component, ite_true, Data.raw, sub_zero, vel] using
    h.trans (mul_le_mul_right hb _)

private theorem columns (hc : q.HolderConjugate p) {F G : Force} {v : Field} {B : ℝ≥0∞}
    (hF : MemLp F (ENNReal.ofReal q) (dx Ω)) (hG : MemLp G (ENNReal.ofReal q) (dx Ω))
    (hd : ∀ i, MemLp (Dx i v) (ENNReal.ofReal p) (dx Ω))
    (hb : ∀ i, eLpNorm (Dx i v) (ENNReal.ofReal p) (dx Ω) ≤ B) :
    ‖(∫ x, pair (F x) (grad v x) ∂dx Ω) - (∫ x, pair (G x) (grad v x) ∂dx Ω)‖ₑ ≤
      eLpNorm (F - G) (ENNReal.ofReal q) (dx Ω) * (B + B) := by
  have hcol (i : Fin 2) :
      ‖pairing Ω (fun x => F x i) (Dx i v) - pairing Ω (fun x => G x i) (Dx i v)‖ₑ ≤
        eLpNorm (F - G) (ENNReal.ofReal q) (dx Ω) * B := by
    rw [← pairing_sub hc (hF.eval i) (hG.eval i) (hd i)]
    have hm := (hF.eval i).sub (hG.eval i)
    refine (pairing_le hc hm (hd i).eLpNorm_lt_top).trans (mul_le_mul' ?_ (hb i))
    exact eLpNorm_mono hm.aestronglyMeasurable (fun x => norm_le_pi_norm ((F - G) x) i)
  rw [stress_sum hc hF hd, stress_sum hc hG hd, ← Finset.sum_sub_distrib,
    Fin.sum_univ_two, mul_add]
  exact (eNorm_add_le _ _).trans (add_le_add (hcol 0) (hcol 1))

/-- At a fixed positive lag the smooth stress action has a finite Lipschitz
constant independent of the two compactly supported tensors. -/
theorem bound {K : Set Plane} {D : FixedDomain.Data} (H : ClassicalData.Symmetric K D)
    {a τ q : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < τ) (hq : 2 ≤ q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ F G : Force, SmoothTest (exterior K a) F →
      SmoothTest (exterior K a) G →
      let Ω := exterior K a
      eLpNorm (ClassicalData.vel D a τ (ClassicalData.div F) -
        ClassicalData.vel D a τ (ClassicalData.div G)) (ENNReal.ofReal q) (dx Ω) ≤
        C * eLpNorm (F - G) (ENNReal.ofReal q) (dx Ω) := by
  have hc := Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)
  have hp₂ := conj_le_two hq
  obtain ⟨B, hB, hb⟩ := gradient_bound H ha ht hc.symm.lt hp₂
  refine ⟨B + B, ENNReal.add_lt_top.mpr ⟨hB, hB⟩, ?_⟩
  intro F G hF hG Ω
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have hf := div_mem hF (ENNReal.ofReal q)
  have hg := div_mem hG (ENNReal.ofReal q)
  have hu := (H.extension a ha τ ht q hc.lt _ hf).1
  have hw := (H.extension a ha τ ht q hc.lt _ hg).1
  apply Window.norm_le_of_test hc (hu.sub hw).aestronglyMeasurable
  intro g htest _
  have ho := VolterraBridge.open_domain H.body a
  have hv := H.interior a ha τ ht _ hc.symm.lt hp₂ g htest
  have hm := (H.extension a ha τ ht _ hc.symm.lt g htest).1
  have hd := gradient_mem H ha ht hc.symm.lt hp₂ htest
  change ‖pairing Ω (vel D a τ (ClassicalData.div F) - vel D a τ (ClassicalData.div G)) g‖ₑ ≤ _
  rw [pairing_sub hc hu hw htest, velocity_pair H ha ht hc hf htest,
    velocity_pair H ha ht hc hg htest, div_parts ho hc hF hv hm hd, div_parts ho hc hG hv hm hd,
    neg_sub_neg, ← neg_sub, eNorm_neg]
  refine (columns hc (test_mem hF _) (test_mem hG _) hd (hb g htest)).trans ?_
  rw [← add_mul, mul_left_comm, mul_assoc]

end Finn.StokesStressBound
