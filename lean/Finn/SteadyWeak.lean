-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarBridge
public import Finn.RestTrial

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SteadyWeak

open scoped ContDiff
open Vorticity

variable {Ω K : Set Plane} {U E φ : Field} {η : Speed} {u : Flow} {a : ℝ} {T : Evolution}

def terms (U φ : Field) (y : Plane) : ℝ :=
  inner ℝ (U y) (Dx 0 φ y + lap φ y) + pair (tensor U U y) (grad φ y)

def Equation (Ω : Set Plane) (U : Field) : Prop :=
  ∀ φ, SmoothTest Ω φ → (∀ y, divV φ y = 0) →
    Integrable (terms U φ) (dx Ω) ∧ (∫ y, terms U φ y ∂dx Ω) = 0

def probe (η : Speed) (φ : Field) : Flow := fun t => η t • φ

theorem dx_scale (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (i : Fin 2) :
    Dx i (c • φ) = c • Dx i φ := by
  funext y
  rw [Dx, fderiv_const_smul (hφ.differentiable (by simp) y)]
  rfl

theorem lap_scale (hφ : SmoothTest Ω φ) (c : ℝ) (y : Plane) :
    lap (c • φ) y = c • lap φ y := by
  rw [lap, lap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dx_scale hφ.1, dx_scale (Tested.smooth_Dx hφ i).1]
  rfl

theorem probe_test (hη : TimeTest univ η) (hφ : SmoothTest Ω φ)
    (hd : ∀ y, divV φ y = 0) : Test Ω univ (probe η φ) := by
  have hc : IsCompact (tsupport η ×ˢ tsupport φ) := hη.2.1.prod hφ.2.1
  have hs : tsupport (Function.uncurry (probe η φ)) ⊆ tsupport η ×ˢ tsupport φ := by
    refine closure_minimal (fun p hp => ?_) hc.isClosed
    change η p.1 • φ p.2 ≠ 0 at hp
    exact ⟨subset_tsupport _ (left_ne_zero_of_smul hp),
      subset_tsupport _ (right_ne_zero_of_smul hp)⟩
  refine ⟨(hη.1.comp contDiff_fst).smul (hφ.1.comp contDiff_snd),
    hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (prod_mono (subset_univ _) hφ.2.2), ?_⟩
  intro t y
  simp only [probe, divV, dx_scale hφ.1, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul, ← Finset.mul_sum]
  rw [show ∑ i, Dx i φ y i = 0 from hd y, mul_zero]

theorem expand (hη : TimeTest univ η) (hφ : SmoothTest Ω φ) (t : ℝ) (y : Plane) :
    inner ℝ (U y) (deriv (fun r => probe η φ r y) t + unitDrive t • Dx 0 (probe η φ t) y +
      lap (probe η φ t) y) - pair (negativeProduct (fun _ => U) (fun _ => U) t y)
      (grad (probe η φ t) y) =
    deriv η t * inner ℝ (U y) (φ y) + η t * terms U φ y := by
  have he : deriv (fun r => probe η φ r y) t = deriv η t • φ y :=
    ((hη.1.differentiable (by simp) t).hasDerivAt.smul_const (φ y)).deriv
  rw [he, show unitDrive t = 1 from rfl, one_smul, probe, dx_scale hφ.1, lap_scale hφ]
  simp only [terms, negativeProduct, pair, grad, dx_scale hφ.1, Pi.smul_apply,
    Pi.neg_apply, inner_add_right, inner_neg_left, real_inner_smul_right,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem average (hη : TimeTest univ η) (hn : (∫ t, η t) = 1) (A B : ℝ) :
    (∫ t, deriv η t * A + η t * B) = B := by
  have hi := hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1
  have hd := hη.derivative.1.continuous.integrable_of_hasCompactSupport
    (μ := volume) hη.derivative.2.1
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (hη.1.differentiable (by simp) t).hasDerivAt) hd hi
  rw [integral_add (hd.mul_const A) (hi.mul_const B), integral_mul_const,
    integral_mul_const, hz, hn, zero_mul, one_mul, zero_add]

/-- Test the unsteady equation against a time bump of integral one.
The equalities on individual slices hold for the actual representatives
and imply equality on the product by joint measurability. -/
theorem stationary (hm : FarBridge.MomentumLaw K T E) (hu : Entire K T E a u)
    (he : ∀ t, u t =ᵐ[dx (exterior K a)] u 0) : Equation (exterior K a) (u 0) := by
  let Ω := exterior K a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let η := b.normed volume
  have hη : TimeTest univ η :=
    ⟨b.contDiff_normed, b.hasCompactSupport_normed, subset_univ _⟩
  have hn : (∫ t, η t) = 1 := b.integral_normed
  have hj : AEStronglyMeasurable (Function.uncurry u) (volume.prod (dx Ω)) := by
    simpa only [whole, Measure.restrict_univ] using hu.1.2.2.2.1
  have ha := RestEnergy.joint_ae (v := fun _ => u 0) hj
    ((hu.2 0).restrict.comp_snd) he
  intro φ hφ hd
  obtain ⟨hi,hz⟩ := hm _ hu.1 _ (probe_test hη hφ hd)
  let f := fun p : ℝ × Plane =>
    deriv η p.1 * inner ℝ (u 0 p.2) (φ p.2) + η p.1 * terms (u 0) φ p.2
  have hh : Integrable f (volume.prod (dx Ω)) ∧ (∫ p, f p ∂volume.prod (dx Ω)) = 0 := by
    suffices hq : (fun p : ℝ × Plane => inner ℝ (u p.1 p.2)
        (deriv (fun t => probe η φ t p.2) p.1 + unitDrive p.1 • Dx 0 (probe η φ p.1) p.2 +
          lap (probe η φ p.1) p.2) - pair (negativeProduct u u p.1 p.2)
          (grad (probe η φ p.1) p.2)) =ᵐ[volume.prod (dx Ω)] f from
      ⟨hi.congr hq, (integral_congr_ae hq).symm.trans hz⟩
    filter_upwards [ha] with p hp
    change u p.1 p.2 = u 0 p.2 at hp
    have hq : negativeProduct u u p.1 p.2 =
        negativeProduct (fun _ => u 0) (fun _ => u 0) p.1 p.2 := by
      funext i
      simp only [negativeProduct, Pi.neg_apply, tensor, hp]
    rw [hp,hq]
    exact expand hη hφ _ _
  have hb : (fun y => ∫ t, f (t,y)) = terms (u 0) φ :=
    funext fun y => average hη hn (inner ℝ (u 0 y) (φ y)) (terms (u 0) φ y)
  have h0 := hh.2
  rw [integral_prod_symm f hh.1, hb] at h0
  exact ⟨hb ▸ hh.1.integral_prod_right, h0⟩

end Finn.SteadyWeak
