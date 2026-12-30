-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.WindowStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraTop
open Window

/-! The autonomous Stokes operators needed on the high side of Lemma 2.
The auxiliary evolution ignores its speed, and uses the same Stokes
semigroup for its adjoint. All its laws concern zero drift only. -/

def frozen (T : Evolution) : Evolution where
  forward a _ := T.forward a 0
  adjoint a _ := T.forward a 0
  projected a _ := T.projected a 0
  divergence a _ := T.divergence a 0

structure Laws (K : Set Plane) (T : Evolution) (P : Projection) : Prop where
  stokes : Stokes K T
  helmholtz : Helmholtz K P
  composition : Composition K (frozen T)
  duality : Duality K (frozen T) P

abbrev X (Ω : Set Plane) (q : ℝ) := Lp Vec (ENNReal.ofReal q) (dx Ω)

def Good (Ω : Set Plane) (q : ℝ) (f : Field) : Prop :=
  MemLp f (ENNReal.ofReal q) (dx Ω) ∧ Solenoidal Ω f

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q t s k : ℝ} {f : Field}

theorem exponent_fact (hq : 1 < q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le⟩

private theorem zero_speed : MeasurableSpeed 0 :=
  ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩

namespace Laws

/-- This gradient bound is just (ds), applied to zero speed. -/
theorem gradient (H : Laws K T P) : LowGradient K (frozen T) := by
  intro k _ q hq r hqr hr
  obtain ⟨C, hC, h⟩ := H.stokes.1 true q hq r hqr hr
  exact ⟨C, hC, fun a ha _ _ s t ht => h a ha s t (sub_pos.mp ht.1)⟩

/-- Smoothing of the first column up to infinity. No estimate for a
nonzero speed enters the finite-exponent duality or the half-step. -/
theorem derivative_top (H : Laws K T P) (hk : 0 < k) (hq : 2 < q) :
    ∃ B : ℝ, 0 < B ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t : ℝ, t-s ∈ Ioc 0 k →
    ∀ g : Field, MemLp g (ENNReal.ofReal q) (dx (exterior K a)) →
      eLpNorm (T.divergence a 0 t s (column g)) ⊤ (dx (exterior K a)) ≤
        ENNReal.ofReal (B * decay (t-s) q ⊤ (1/2)) *
          eLpNorm g (ENNReal.ofReal q) (dx (exterior K a)) :=
  stokes_derivative (T := frozen T) H.stokes H.helmholtz H.composition H.duality H.gradient hk hq

/-- Direct diagonal duality gives one constant for the *whole* positive
time axis. This allows a global Volterra solve without cutting off the kernel. -/
theorem diagonal (H : Laws K T P) (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t : ℝ, s < t →
    ∀ f : Field, MemLp f (ENNReal.ofReal q) (dx (exterior K a)) →
      (Solenoidal (exterior K a) f →
        eLpNorm (T.forward a 0 t s f) (ENNReal.ofReal q) (dx (exterior K a)) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a))) ∧
      eLpNorm (T.divergence a 0 t s (column f)) (ENNReal.ofReal q) (dx (exterior K a)) ≤
        ENNReal.ofReal (C * (t-s) ^ (-(1/2:ℝ))) *
          eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  have hq' : 1 < q := by linarith
  have hqp := Real.HolderConjugate.conjExponent hq'
  obtain ⟨D, hD, hP⟩ := H.helmholtz _ hqp.symm.lt
  obtain ⟨A, hA, hS⟩ := H.stokes.1 false _ hqp.symm.lt _ le_rfl (conj_le_two hq.le)
  obtain ⟨B, hB, hG⟩ := H.stokes.1 true _ hqp.symm.lt _ le_rfl (conj_le_two hq.le)
  refine ⟨(A+B)*D, by positivity, ?_⟩
  intro a ha s t ht f hf
  let Ω := exterior K a
  let : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have hτ := sub_pos.mpr ht
  obtain ⟨hc, he⟩ := column_size f _ _ hf
  constructor
  · intro hsol
    have hm := (H.composition.1 false q hq' a ha 0 zero_speed s t ht f ⟨hf, hsol⟩).1
    apply norm_le_of_test hqp hm
    intro g hg hi
    obtain ⟨hp, hs, hb⟩ := hP a ha g hg
    have h := hS a ha s t ht _ hp hs
    simp only [output, Bool.false_eq_true, ↓reduceIte, loss,
      decay_diagonal hqp.symm.pos, mul_one] at h
    have hi' := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.eLpNorm_lt_top)
    have hd := (H.duality a ha 0 zero_speed s t ht q hq.le q le_rfl g hg).1
      false f ⟨hf, hsol⟩ hi
    change ‖pairing Ω (T.forward a 0 t s f) g‖ₑ ≤ _
    simp only [flow, Bool.false_eq_true, ↓reduceIte, Bool.not_false, neg_neg, frozen] at hd
    rw [hd]
    refine (pairing_le hqp hf hi').trans ((mul_le_mul_right
      (h.trans (mul_le_mul_right hb _)) _).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A+B)]
    refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hB.le)) _) _) _)
    exact le_of_eq (by ac_rfl)
  · have hm := (H.composition.2 q hq.le a ha 0 zero_speed s t ht _ hc).1
    apply norm_le_of_test hqp hm
    intro g hg hi
    obtain ⟨hp, hs, hb⟩ := hP a ha g hg
    have h := hG a ha s t ht _ hp hs
    have hd' : decay (t-s) (Real.conjExponent q)
        (ENNReal.ofReal (Real.conjExponent q)) (loss true) = (t-s) ^ (-(1/2:ℝ)) := by
      simp [decay, loss, ENNReal.toReal_ofReal hqp.symm.nonneg]
    rw [hd'] at h
    have hi' := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.eLpNorm_lt_top)
    have hd := (H.duality a ha 0 zero_speed s t ht q hq.le q le_rfl g hg).2 _ hc hi
    change ‖pairing Ω (T.divergence a 0 t s (column f)) g‖ₑ ≤ _
    simp only [frozen] at hd
    rw [hd, eNorm_neg]
    have hh := tensor_pairing_le hqp hc hi'
    rw [he] at hh
    refine hh.trans ((mul_le_mul_right (h.trans (mul_le_mul_right hb _)) _).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (A+B)*D), ENNReal.ofReal_mul hB.le,
      ENNReal.ofReal_mul (by positivity : 0 ≤ A+B)]
    refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hA.le)) _) _) _) _)
    exact le_of_eq (by ac_rfl)

end Laws
end Finn.VolterraTop
