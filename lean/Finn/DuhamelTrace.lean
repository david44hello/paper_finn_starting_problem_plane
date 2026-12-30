-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakPropagation
public import Finn.TestedDual
public import Finn.VolterraRestartBridge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelTrace

open Window VolterraSpace VolterraBridge

/-! Initial traces for the projected and divergence terms. The reversed
drift depends on the terminal time, so the correction to each Stokes orbit
must be small uniformly over the whole class of signed drifts. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q s t : ℝ} {h d : Speed} {f g : Field}

section Estimates

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)

/-- The Volterra correction for inputs bounded by M / √u. For a velocity
the integral gains √t. For a differentiated velocity it is bounded. -/
private theorem correction_le (j : Bool) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {d : Speed}, Drift d → ∀ (f : Field)
      (Y : ℝ → X (exterior K a) q) (i : Fin 2) (t : ℝ), 0 < t →
      ∀ M : ℝ≥0∞, M < ⊤ →
      (∀ u ∈ Ioo 0 t, ‖Y u‖ₑ ≤ ENNReal.ofReal (u ^ (-(1/2:ℝ))) * M) →
      ‖D.reconstruct d f Y j i t - free K T a q j i f t‖ₑ ≤
        B * ENNReal.ofReal (t ^ (1/2-loss j)) * M := by
  obtain ⟨C, hC, hker⟩ := projected_bound D.stokes D.helmholtz D.lower D.upper j
  have hj : loss j ∈ Ico (0:ℝ) 1 := by cases j <;> norm_num [loss]
  obtain ⟨A, hA, hbeta⟩ := beta_bound hj.1 hj.2
  refine ⟨ENNReal.ofReal C * ENNReal.ofReal A,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro d hd f Y i t ht M hM hY
  have hb := hbeta t ht
  rw [ENNReal.ofReal_mul hA.le] at hb
  rw [Inputs.reconstruct, add_sub_cancel_left, mul_assoc (ENNReal.ofReal C)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (le_trans ?_ (mul_le_mul_left (mul_le_mul_right hb _) _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _ hM.ne]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have htu := sub_pos.mpr hu.2
  rw [mul_assoc _ _ M, mul_assoc _ _ M]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (hY u hu) _) _)
  rw [← ofReal_norm, ← ofReal_norm, ← mul_assoc, ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_mul (by positivity), Inputs.kernel_apply, norm_smul]
  exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (norm_nonneg _) (hd.2 u)).trans
    (hker a D.scale i _ htu (Y u)))

/-- The usual weighted derivative estimate is uniform even as the
starting time of a reflected evolution varies. -/
theorem first_correction (hf : Good (exterior K a) q f) (j : Bool) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {d : Speed}, Drift d →
      ∀ i : Fin 2, ∀ t ∈ Ioc (0:ℝ) 1,
      ‖D.reconstruct d f (D.solution d f) j i t - free K T a q j i f t‖ₑ ≤
        C * ENNReal.ofReal (t ^ (1/2-loss j)) := by
  obtain ⟨L, hL, hY⟩ := Inputs.solution_bound D.stokes D.helmholtz D.lower D.upper one_pos
  obtain ⟨B, hB, hcorr⟩ := correction_le D j
  let M := ENNReal.ofReal L * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a))
  have hM : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top
  refine ⟨B * M, ENNReal.mul_lt_top hB hM, ?_⟩
  intro d hd i t ht
  rw [mul_right_comm B M]
  refine hcorr hd f _ i t ht.1 M hM ?_
  intro u hu
  have hy := hY D hd hf (D.solution_spec hd hf).1 u ⟨hu.1, hu.2.le.trans ht.2⟩
  rwa [ENNReal.ofReal_mul hL.le, mul_comm (ENNReal.ofReal L), mul_assoc] at hy

/-- A locally bounded first derivative of the Stokes orbit removes the
initial singularity of the derivative solution, uniformly in the drift. -/
theorem bounded_solution (hf : Good (exterior K a) q f)
    (hfree : ∃ N : ℝ≥0∞, N < ⊤ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖free K T a q true 0 f t‖ₑ ≤ N) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ {d : Speed}, Drift d → ‖D.solution d f t‖ₑ ≤ M := by
  obtain ⟨N, hN, hfree⟩ := hfree
  obtain ⟨C, hC, hc⟩ := first_correction D hf true
  refine ⟨C + N, ENNReal.add_lt_top.mpr ⟨hC, hN⟩, ?_⟩
  filter_upwards [hfree, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with t hft ht ht'
  intro d hd
  have h := hc hd 0 t ⟨ht, le_of_lt ht'⟩
  rw [← D.first_eq (D.solution_spec hd hf).1 ht] at h
  simp only [loss, ↓reduceIte, sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h
  exact (sub_add_cancel (D.solution d f t) (free K T a q true 0 f t)) ▸
    (eNorm_add_le _ _).trans (add_le_add h hft)

/-- Reinsert the bounded solution into the derivative reconstruction.
On (0,t) its weighted bound now has the extra factor √t. -/
theorem derivative_correction (hf : Good (exterior K a) q f)
    (hfree : ∃ N : ℝ≥0∞, N < ⊤ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖free K T a q true 0 f t‖ₑ ≤ N) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ {d : Speed}, Drift d → ∀ i,
      ‖D.reconstruct d f (D.solution d f) true i t - free K T a q true i f t‖ₑ ≤
        C * ENNReal.ofReal (t ^ (1/2:ℝ)) := by
  obtain ⟨M, hM, hm⟩ := bounded_solution D hf hfree
  obtain ⟨k, hk, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  obtain ⟨B, hB, hcorr⟩ := correction_le D true
  refine ⟨B * M, ENNReal.mul_lt_top hB hM, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hk)]
    with t ht htk
  intro d hd i
  have hy (u : ℝ) (hu : u ∈ Ioo 0 t) : ‖D.solution d f u‖ₑ ≤
      ENNReal.ofReal (u ^ (-(1/2:ℝ))) * (ENNReal.ofReal (t ^ (1/2:ℝ)) * M) := by
    refine (hsub (show u ∈ Ioo 0 k from ⟨hu.1, hu.2.trans htk⟩) hd).trans ?_
    rw [← mul_assoc]
    apply le_mul_of_one_le_left zero_le
    have hu₀ := hu.1
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal,
      Real.rpow_neg hu₀.le, one_le_inv_mul₀ (by positivity)]
    exact Real.rpow_le_rpow hu₀.le hu.2.le (by norm_num)
  have h := hcorr hd f _ i t ht _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM) hy
  simpa only [loss, ↓reduceIte, sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one,
    ← mul_assoc, mul_right_comm B M] using h

end Estimates

/-- Only zero-speed velocity continuity at the initial instant is used
for the projected trace. -/
def StokesVelocity (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ g : Field, SmoothTest (exterior K a) g →
    (∀ y, divV g y = 0) →
    Tendsto (fun u => eLpNorm (T.forward a 0 u 0 g - g) 2 (dx (exterior K a)))
      (𝓝[>] (0:ℝ)) (𝓝 0)

/-- The corresponding zero-speed input for the divergence trace concerns
only the two derivatives of smooth compactly supported solenoidal data. -/
def StokesGradient (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ g : Field, SmoothTest (exterior K a) g →
    (∀ y, divV g y = 0) → ∀ i : Fin 2,
    Tendsto (fun u => eLpNorm (Dx i (T.forward a 0 u 0 g) - Dx i g) 2 (dx (exterior K a)))
      (𝓝[>] (0:ℝ)) (𝓝 0)

private theorem lag_tendsto (s : ℝ) :
    Tendsto (fun t => t - s) (𝓝[>] s) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [sub_self] using
      (show Tendsto (fun t => t) (𝓝[>] s) (𝓝 s) from nhdsWithin_le_nhds).sub_const s
  · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht

private theorem add_limit {U V : Flow}
    (hu : Tendsto (fun t => eLpNorm (U t - V t) 2 (dx Ω)) (𝓝[>] s) (𝓝 0))
    (hv : Tendsto (fun t => eLpNorm (V t - g) 2 (dx Ω)) (𝓝[>] s) (𝓝 0)) :
    Tendsto (fun t => eLpNorm (U t - g) 2 (dx Ω)) (𝓝[>] s) (𝓝 0) := by
  have ht := hu.add hv
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro t
  simpa only [sub_add_sub_cancel] using
    (eLpNorm_add_le (μ := dx Ω) (f := U t - V t) (g := V t - g)
      (one_le_two : (1:ℝ≥0∞) ≤ 2))

section Comparison

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)

/-- Comparison with the same free orbit for every terminal time, with
no continuity or measurability needed in the family of drifts. -/
private theorem compare_free (hg : Good (exterior K a) q g) (j : Bool) (i : Fin 2)
    (U : Flow) (d : ℝ → Speed) (hd : ∀ t, Drift (d t))
    (he : ∀ t > s, U t =ᵐ[dx (exterior K a)]
      D.reconstruct (d t) g (D.solution (d t) g) j i (t-s))
    (hc : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ {b : Speed}, Drift b →
      ‖D.reconstruct b g (D.solution b g) j i u - free K T a q j i g u‖ₑ ≤
        C * ENNReal.ofReal (u ^ (1/2:ℝ))) :
    Tendsto (fun t => eLpNorm (U t - component j i (T.forward a 0 (t-s) 0 g))
      (ENNReal.ofReal q) (dx (exterior K a))) (𝓝[>] s) (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := hc
  have hτ := lag_tendsto s
  have hpow : Tendsto (fun u : ℝ => ENNReal.ofReal (u ^ (1/2:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hp : Continuous (fun u : ℝ => ENNReal.ofReal (u ^ (1/2:ℝ))) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/2))
    simpa only [Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), ENNReal.ofReal_zero] using
      (hp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hb := ENNReal.Tendsto.const_mul (a := C) (hpow.comp hτ) (.inr hC.ne)
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin, hτ.eventually hc] with t ht hct
  have hfree := free_ae D.stokes D.lower D.upper D.scale hg (sub_pos.mpr ht) j i
  have heq := (Lp.coeFn_sub _ _).trans ((he t ht).symm.sub hfree)
  have H := hct (hd t)
  rw [Lp.eNorm_def, eLpNorm_congr_ae heq] at H
  exact H

end Comparison

private theorem good_two (hg : Datum Ω g) : Good Ω 2 g := by
  simpa only [Good, Datum, ENNReal.ofReal_ofNat] using hg

/-- At a fixed starting time the adjoint and the Stokes velocity differ
by a term tending to zero in L². -/
theorem velocity_difference (hs : Stokes K T) (hp : Helmholtz K P) (L : LowStokes K T P)
    (hr : LowRep K T P) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (s : ℝ) (hg : Datum (exterior K a) g) :
    Tendsto (fun t => eLpNorm (T.adjoint a h t s g - T.forward a 0 (t-s) 0 g)
      2 (dx (exterior K a))) (𝓝[>] s) (𝓝 0) := by
  let := exponent_fact one_lt_two
  let D := L.inputs hs hp ha one_lt_two le_rfl
  have hf := good_two hg
  let d (t u : ℝ) := signedSpeed true h (-t+u)
  obtain ⟨C, hC, hb⟩ := first_correction D hf false
  conv => arg 1; ext t; arg 2; rw [← ENNReal.ofReal_ofNat (n := 2)]
  refine compare_free D hf false 0 (fun t => T.adjoint a h t s g) d
    (fun t => signed_drift hh true (-t)) ?_ ⟨C, hC, ?_⟩
  · intro t ht
    simpa only [d, flow, ↓reduceIte, neg_neg, show -(-t+(t-s)) = s by ring] using
      hr a 2 D true h hh (-t) (t-s) (sub_pos.mpr ht) g hf
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with u hu hu'
    intro b hd
    simpa only [loss, Bool.false_eq_true, ↓reduceIte, sub_zero] using
      hb hd 0 u ⟨hu, le_of_lt hu'⟩

/-- For a solenoidal L² datum the boundedness of only the first zero-speed
derivative gives strong L² comparison for both adjoint derivatives. -/
theorem derivative_difference (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (s : ℝ)
    (hg : Datum (exterior K a) g)
    (hfree : ∃ N : ℝ≥0∞, N < ⊤ ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      eLpNorm (Dx 0 (T.forward a 0 u 0 g)) 2 (dx (exterior K a)) ≤ N) (i : Fin 2) :
    Tendsto (fun t => eLpNorm (Dx i (T.adjoint a h t s g) - Dx i (T.forward a 0 (t-s) 0 g))
      2 (dx (exterior K a))) (𝓝[>] s) (𝓝 0) := by
  let := exponent_fact one_lt_two
  let D := L.inputs hs hp ha one_lt_two le_rfl
  have hf := good_two hg
  let d (t u : ℝ) := signedSpeed true h (-t+u)
  obtain ⟨N, hN, hfree⟩ := hfree
  have hb : ∀ᶠ u in 𝓝[>] (0:ℝ), ‖free K T a 2 true 0 g u‖ₑ ≤ N := by
    filter_upwards [hfree, self_mem_nhdsWithin] with u hn hu
    rw [Lp.eNorm_def, eLpNorm_congr_ae (free_ae hs one_lt_two le_rfl ha hf hu true 0),
      ENNReal.ofReal_ofNat]
    exact hn
  obtain ⟨C, hC, hc⟩ := derivative_correction D hf ⟨N, hN, hb⟩
  conv => arg 1; ext t; arg 2; rw [← ENNReal.ofReal_ofNat (n := 2)]
  refine compare_free D hf true i (fun t => Dx i (T.adjoint a h t s g)) d
    (fun t => signed_drift hh true (-t)) ?_ ⟨C, hC, ?_⟩
  · intro t ht
    simpa only [d, flow, component, ↓reduceIte, neg_neg, show -(-t+(t-s)) = s by ring] using
      component_eq hK hi hr D hh true (-t) (sub_pos.mpr ht) hf true i
  · filter_upwards [hc] with u hu
    exact fun {_} hd => hu hd i

private theorem dx_mem (hg : SmoothTest Ω g) (i : Fin 2) : MemLp (Dx i g) 2 (dx Ω) :=
  let ht := Finn.Tested.smooth_Dx hg i
  (ht.1.continuous.memLp_of_hasCompactSupport (μ := volume) ht.2.1).restrict _

private theorem bounded_of_limit {U : Flow} (hg : MemLp g 2 (dx Ω))
    (hu : Tendsto (fun u => eLpNorm (U u - g) 2 (dx Ω)) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ N : ℝ≥0∞, N < ⊤ ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), eLpNorm (U u) 2 (dx Ω) ≤ N := by
  refine ⟨1 + eLpNorm g 2 (dx Ω), ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    hg.eLpNorm_lt_top⟩, ?_⟩
  filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one)] with u h
  simpa only [sub_add_cancel] using
    (eLpNorm_add_le (μ := dx Ω) (f := U u - g) (g := g) (one_le_two : (1:ℝ≥0∞) ≤ 2)).trans
      (add_le_add (le_of_lt h) le_rfl)

/-- Strong L² initial continuity with the initial time fixed and the
terminal time decreasing to it. -/
theorem adjoint_velocity (hs : Stokes K T) (hp : Helmholtz K P) (L : LowStokes K T P)
    (hr : LowRep K T P) (h0 : StokesVelocity K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (s : ℝ)
    (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0) :
    Tendsto (fun t => eLpNorm (T.adjoint a h t s g - g) 2 (dx (exterior K a)))
      (𝓝[>] s) (𝓝 0) :=
  add_limit (U := fun t => T.adjoint a h t s g) (V := fun t => T.forward a 0 (t-s) 0 g)
    (velocity_difference hs hp L hr ha hh s (Geometry.datum_of_smoothTest hg hdiv))
    ((h0 a ha g hg hdiv).comp (lag_tendsto s))

theorem adjoint_derivative (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (h0 : StokesGradient K T) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (s : ℝ) (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0) (i : Fin 2) :
    Tendsto (fun t => eLpNorm (Dx i (T.adjoint a h t s g) - Dx i g) 2 (dx (exterior K a)))
      (𝓝[>] s) (𝓝 0) := by
  have hb := bounded_of_limit (U := fun u => Dx 0 (T.forward a 0 u 0 g))
    (dx_mem hg 0) (h0 a ha g hg hdiv 0)
  exact add_limit (U := fun t => Dx i (T.adjoint a h t s g))
    (V := fun t => Dx i (T.forward a 0 (t-s) 0 g))
    (derivative_difference hK hs hp L hi hr ha hh s (Geometry.datum_of_smoothTest hg hdiv) hb i)
    ((h0 a ha g hg hdiv i).comp (lag_tendsto s))

private theorem grad_diff_le (v w : Field) (Ω : Set Plane) :
    eLpNorm (grad v - grad w) 2 (dx Ω) ≤
      eLpNorm (Dx 0 v - Dx 0 w) 2 (dx Ω) + eLpNorm (Dx 1 v - Dx 1 w) 2 (dx Ω) := by
  have hm (i : Fin 2) : Measurable (Dx i v - Dx i w) :=
    (measurable_fderiv_apply_const ℝ v (axis i)).sub
      (measurable_fderiv_apply_const ℝ w (axis i))
  have hG : Measurable (grad v - grad w) := Measurable.of_eval fun i => hm i
  rw [← eLpNorm_norm _ (hm 0).aestronglyMeasurable,
    ← eLpNorm_norm _ (hm 1).aestronglyMeasurable]
  refine le_trans (eLpNorm_mono hG.aestronglyMeasurable ?_) (eLpNorm_add_le one_le_two)
  intro y
  rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  fin_cases i
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

/-- Strong L² convergence of the actual gradient. This argument never
differentiates a difference of arbitrary pointwise representatives. -/
theorem adjoint_gradient (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (h0 : StokesGradient K T) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (s : ℝ) (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0) :
    Tendsto (fun t => eLpNorm (grad (T.adjoint a h t s g) - grad g) 2 (dx (exterior K a)))
      (𝓝[>] s) (𝓝 0) := by
  have H := adjoint_derivative hK hs hp L hi hr h0 ha hh s hg hdiv
  have ht := (H 0).add (H 1)
  rw [add_zero] at ht
  exact tendsto_const_nhds.squeeze ht (fun _ => zero_le) fun _ => grad_diff_le _ _ _

section Traces

private theorem eventually_mem {U : Flow} (hg : MemLp g 2 (dx Ω))
    (hlim : Tendsto (fun t => eLpNorm (U t - g) 2 (dx Ω)) (𝓝[>] s) (𝓝 0)) :
    ∀ᶠ t in 𝓝[>] s, MemLp (U t) 2 (dx Ω) := by
  filter_upwards [hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with t ht
  have hm : MemLp (U t - g) 2 (dx Ω) := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ht
  simpa only [sub_add_cancel] using hm.add hg

private theorem pairing_limit {U : Flow} (hf : MemLp f 2 (dx Ω)) (hg : MemLp g 2 (dx Ω))
    (hlim : Tendsto (fun t => eLpNorm (U t - g) 2 (dx Ω)) (𝓝[>] s) (𝓝 0)) :
    Tendsto (fun t => pairing Ω f (U t)) (𝓝[>] s) (𝓝 (pairing Ω f g)) := by
  have ht := ENNReal.Tendsto.const_mul hlim (.inr hf.eLpNorm_ne_top)
  rw [mul_zero] at ht
  rw [tendsto_iff_eNorm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_mem hg hlim] with t hu
  have he : pairing Ω f (U t) - pairing Ω f g = pairing Ω f (U t - g) := by
    simp only [pairing, Pi.sub_apply, inner_sub_right]
    exact (integral_sub (Finn.Tested.integrable_inner hf hu)
      (Finn.Tested.integrable_inner hf hg)).symm
  rw [he]
  simpa only [ENNReal.ofReal_ofNat] using
    (pairing_le Real.HolderConjugate.two_two (f := f) (g := U t - g) (Ω := Ω)
      (by simpa using hf) (by simpa using (hu.sub hg).eLpNorm_lt_top))

/-- The projected pairing uses duality on the reflected interval, with a
solenoidal test as datum and the unprojected L² field as observation. -/
theorem projected_measurable (hw : Finn.Window K T) (hd : Duality K T P)
    (hs : Stokes K T) (hp : Helmholtz K P) (L : LowStokes K T P) (hr : LowRep K T P)
    (hP : Smoothing.Projected K T P) (h0 : StokesVelocity K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (s : ℝ)
    (hf : MemLp f 2 (dx (exterior K a))) :
    MildWeak.Trace (exterior K a) s (fun t => T.projected a h t s f)
      (pairing (exterior K a) f) := by
  intro g hg hdiv
  have hg' := Geometry.datum_of_smoothTest hg hdiv
  have hlim := adjoint_velocity hs hp L hr h0 ha hh s hg hdiv
  refine (pairing_limit (U := fun t => T.adjoint a h t s g) hf hg'.1 hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hst
  have hm := (Finn.Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh hst
    hg'.1 hg'.2).2
  have he := (hd a ha h hh (-t) (-s) (neg_lt_neg hst) 2 le_rfl 2 le_rfl f
    (by norm_num [Real.conjExponent]; exact hf)).1 true g
  simp only [velocity, flow, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    neg_neg, ENNReal.ofReal_ofNat] at he
  have hcomm (x y : Field) : pairing (exterior K a) x y = pairing (exterior K a) y x :=
    integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
  rw [hcomm f, he hg' (Finn.Tested.integrable_inner hm hf),
    congr_left (hP a ha h hh s t hst f hf), hcomm g]

/-- The projected field of MildWeak.SpatialLaws. -/
theorem projected (hw : Finn.Window K T) (hd : Duality K T P)
    (hs : Stokes K T) (hp : Helmholtz K P) (L : LowStokes K T P) (hr : LowRep K T P)
    (hP : Smoothing.Projected K T P) (h0 : StokesVelocity K T) :
    ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
      ∀ s : ℝ, ∀ f, MemLp f 2 (dx (exterior K a)) →
      MildWeak.Trace (exterior K a) s (fun t => T.projected a h t s f)
        (pairing (exterior K a) f) :=
  fun _ ha _ _ hh s _ hf => projected_measurable hw hd hs hp L hr hP h0 ha hh s hf

/-- Projecting a solenoidal L² datum preserves the adjoint gradient.
Only the autonomous Stokes projection law is used for this identification. -/
theorem gradient_projected (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (H : VolterraRestart.Laws K T P a 2)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hst : s < t) (hg : Datum (exterior K a) g) :
    grad (T.adjoint a h t s (P a g)) =ᵐ[dx (exterior K a)] grad (T.adjoint a h t s g) := by
  have hf := good_two hg
  obtain ⟨_, _, hP⟩ := hp 2 one_lt_two
  obtain ⟨hm, hsol, _⟩ := hP a ha g hf.1
  have hcont (v) (hv : Good (exterior K a) 2 v) :
      ContinuousOn (T.adjoint a h t s v) (exterior K a) := by
    simpa only [flow, ↓reduceIte, neg_neg] using
      (hi true a ha h hh (-t) (-s) (neg_lt_neg hst) 2 one_lt_two le_rfl v hv).continuousOn
  have he := VolterraRestart.flow_projected hs hp L hr H true one_lt_two le_rfl ha hh
    (neg_lt_neg hst) hf (g := g) EventuallyEq.rfl
  simp only [flow, ↓reduceIte, neg_neg] at he
  have ho := open_domain hK a
  have hagree := VolterraRestart.agree_of_eqOn ho
    (Measure.eqOn_open_of_ae_eq he ho (hcont _ ⟨hm, hsol⟩) (hcont _ hf))
  filter_upwards [ae_all_iff.mpr (fun i => hagree true i)] with y hy
  exact funext hy

private theorem stress_eq {F : Force} (hf : MemLp F 2 (dx Ω))
    (hg : ∀ i, MemLp (Dx i g) 2 (dx Ω)) :
    MildWeak.stress Ω F g = ∑ i, pairing Ω (fun y => F y i) (Dx i g) := by
  unfold MildWeak.stress pair grad pairing
  exact integral_finsetSum _ fun i _ => Finn.Tested.integrable_inner (hf.eval i) (hg i)

private theorem stress_limit {F : Force} {U : Flow} (hf : MemLp F 2 (dx Ω))
    (hg : SmoothTest Ω g)
    (hlim : ∀ i, Tendsto (fun t => eLpNorm (Dx i (U t) - Dx i g) 2 (dx Ω))
      (𝓝[>] s) (𝓝 0)) :
    Tendsto (fun t => MildWeak.stress Ω F (U t)) (𝓝[>] s) (𝓝 (MildWeak.stress Ω F g)) := by
  rw [stress_eq hf (dx_mem hg)]
  have hp (i) := pairing_limit (U := fun t => Dx i (U t)) (hf.eval i) (dx_mem hg i) (hlim i)
  refine (tendsto_finsetSum Finset.univ fun i _ => hp i).congr' ?_
  have hm (i) := eventually_mem (U := fun t => Dx i (U t)) (dx_mem hg i) (hlim i)
  filter_upwards [eventually_all.mpr hm] with t ht
  exact (stress_eq hf ht).symm

/-- The negative sign is the spatial integration by parts in stress duality.
Window membership justifies the original scalar test at each positive lag. -/
theorem divergence_measurable (hK : Body K) (hw : Finn.Window K T) (hd : Duality K T P)
    (hs : Stokes K T) (hp : Helmholtz K P) (L : LowStokes K T P)
    (hi : Interior K T) (hr : LowRep K T P) (H : VolterraRestart.Laws K T P a 2)
    (h0 : StokesGradient K T) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (s : ℝ) {F : Force} (hf : MemLp F 2 (dx (exterior K a))) :
    MildWeak.Trace (exterior K a) s (fun t => T.divergence a h t s F)
      (fun g => -MildWeak.stress (exterior K a) F g) := by
  intro g hg hdiv
  have hg' := Geometry.datum_of_smoothTest hg hdiv
  have hlim := adjoint_derivative hK hs hp L hi hr h0 ha hh s hg hdiv
  refine (stress_limit (U := fun t => T.adjoint a h t s g) hf hg hlim).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hst
  have hm := Finn.Tested.divergence_mem hw ha hh hst hf
  have he := (hd a ha h hh s t hst 2 le_rfl 2 le_rfl g
    (by norm_num [Real.conjExponent]; exact hg'.1)).2 F (by simpa using hf)
      (Finn.Tested.integrable_inner hm hg'.1)
  rw [he]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [gradient_projected hK hs hp L hi hr H ha hh hst hg'] with y hy
  rw [hy]

/-- The divergence field of MildWeak.SpatialLaws. -/
theorem divergence (hK : Body K) (hw : Finn.Window K T) (hd : Duality K T P)
    (hs : Stokes K T) (hp : Helmholtz K P) (L : LowStokes K T P)
    (hi : Interior K T) (hr : LowRep K T P) (H : VolterraRestart.LowLaws K T P)
    (h0 : StokesGradient K T) :
    ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
      ∀ s : ℝ, ∀ F, MemLp F 2 (dx (exterior K a)) →
      MildWeak.Trace (exterior K a) s (fun t => T.divergence a h t s F)
        (fun g => -MildWeak.stress (exterior K a) F g) :=
  fun a ha _ _ hh s _ hf => divergence_measurable hK hw hd hs hp L hi hr
    (H a ha 2 one_lt_two le_rfl) h0 ha hh s hf

end Traces

end Finn.DuhamelTrace
