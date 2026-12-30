-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraLow
public import Finn.VolterraTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelOff

open Window VolterraSpace VolterraBridge

/-! Section 2. Extend the diagonal adjoint identities to the entire finite
upper triangle. On the data side only the original scalar pairing has to
be integrable. All smoothing and linearity take place on the test side. -/

/-- The velocity and stress identities with the test exponent conjugate
to the data exponent. -/
def Diagonal (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    ∀ q : ℝ, 2 ≤ q → ∀ g : Field,
    let Ω := exterior K a
    MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx Ω) →
    (∀ b f, (velocity T b).good Ω (ENNReal.ofReal q) f →
      Integrable (fun y => inner ℝ (flow T b a h t s f y) (g y)) (dx Ω) →
      pairing Ω (flow T b a h t s f) g = pairing Ω f (flow T (!b) a h (-s) (-t) (P a g))) ∧
    (∀ F : Force, MemLp F (ENNReal.ofReal q) (dx Ω) →
      Integrable (fun y => inner ℝ (T.divergence a h t s F y) (g y)) (dx Ω) →
      pairing Ω (T.divergence a h t s F) g =
        -(∫ y, pair (F y) (grad (T.adjoint a h t s (P a g)) y) ∂dx Ω))

variable {Ω K : Set Plane} {T : Evolution} {P : Projection}
  {a p q t : ℝ} {f g : Field} {d : Speed}

/-- Cut off the amplitude of a measurable representative on an exhaustion
by finite measure sets. The cut acts on the original test, so it cuts off
even a pairing for which only scalar integrability is available. -/
theorem test_truncations (hp : 0 < p) (hg : MemLp g (ENNReal.ofReal p) (dx Ω))
    (Q : ℝ≥0∞) :
    ∃ z : ℕ → Field, (∀ n, MemLp (z n) Q (dx Ω)) ∧
      (∀ n, MemLp (z n) (ENNReal.ofReal p) (dx Ω)) ∧
      Tendsto (fun n => eLpNorm (z n - g) (ENNReal.ofReal p) (dx Ω)) atTop (𝓝 0) ∧
      ∀ v : Field, Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω) →
        (∀ n, Integrable (fun y => inner ℝ (v y) (z n y)) (dx Ω)) ∧
        Tendsto (fun n => pairing Ω v (z n)) atTop (𝓝 (pairing Ω v g)) := by
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have hm := hg.aestronglyMeasurable
  let S (n : ℕ) := spanningSets (dx Ω) n ∩ {y | ‖hm.mk g y‖ ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (S n) := (measurableSet_spanningSets _ _).inter
    (measurableSet_le hm.stronglyMeasurable_mk.measurable.norm measurable_const)
  have hS (y : Plane) : ∀ᶠ n in atTop, y ∈ S n :=
    (eventually_mem_spanningSets (dx Ω) y).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖hm.mk g y‖))
  let z (n : ℕ) := (S n).indicator g
  have hz (n : ℕ) : MemLp (z n) (ENNReal.ofReal p) (dx Ω) :=
    hg.indicator (hs n).nullMeasurableSet
  refine ⟨z, ?_, hz, ?_, ?_⟩
  · intro n
    rw [show z n = (S n).indicator g from rfl,
      memLp_indicator_iff_restrict (hs n).nullMeasurableSet]
    have : IsFiniteMeasure ((dx Ω).restrict (S n)) := by
      refine isFiniteMeasure_restrict.mpr (ne_of_lt ?_)
      exact (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top _ n)
    apply MemLp.of_bound hm.restrict (n : ℝ)
    filter_upwards [ae_restrict_mem (hs n), ae_restrict_of_ae hm.ae_eq_mk] with y hy he
    rw [he]
    exact hy.2
  · have hfin := (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hm).mp hg
    rw [ENNReal.toReal_ofReal hp.le] at hfin
    have hd (n : ℕ) := ((hz n).sub hg).aestronglyMeasurable
    have hlim : Tendsto (fun n => ∫⁻ y, ‖(z n - g) y‖ₑ ^ p ∂dx Ω) atTop
        (𝓝 (∫⁻ _ : Plane, (0 : ℝ≥0∞) ∂dx Ω)) := by
      refine tendsto_lintegral_of_dominated_convergence' (fun y => ‖g y‖ₑ ^ p)
        (fun n => (hd n).eNorm.pow_const p) (fun n => ae_of_all _ fun y => ?_)
        hfin.ne (ae_of_all _ fun y => ?_)
      · by_cases hy : y ∈ S n <;> simp [z, hy, ENNReal.zero_rpow_of_pos hp]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hS y] with n hn
        simp [z, hn, ENNReal.zero_rpow_of_pos hp]
    rw [lintegral_zero] at hlim
    simp_rw [fun n => norm_formula hp (hd n)]
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] using
      (ENNReal.continuous_rpow_const (y := 1/p) |>.tendsto 0).comp hlim
  · intro v hi
    have hint (n : ℕ) : Integrable (fun y => inner ℝ (v y) (z n y)) (dx Ω) := by
      refine (hi.indicator (hs n)).congr (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ S n <;> simp [z, hy]
    refine ⟨hint, ?_⟩
    unfold pairing
    refine tendsto_integral_of_dominated_convergence (fun y => ‖inner ℝ (v y) (g y)‖)
      (fun n => (hint n).aestronglyMeasurable) hi.norm (fun n => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => ?_)
    · by_cases hy : y ∈ S n <;> simp [z, hy]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hS y] with n hn
      exact congrArg (inner ℝ (v y)) (indicator_of_mem hn g).symm

/-- Only the projected low branch has to respect subtraction. The derivative
identity is required for the adjoint alone, one column at a time. -/
def ProjectedSub (K : Set Plane) (T : Evolution) (P : Projection) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    ∀ p : ℝ, 1 < p → p ≤ 2 → ∀ u v : Field,
    let Ω := exterior K a
    MemLp u (ENNReal.ofReal p) (dx Ω) → MemLp v (ENNReal.ofReal p) (dx Ω) →
    (∀ b, flow T b a h (-s) (-t) (P a (u - v)) =ᵐ[dx Ω]
      flow T b a h (-s) (-t) (P a u) - flow T b a h (-s) (-t) (P a v)) ∧
    (∀ i, Dx i (T.adjoint a h t s (P a (u - v))) =ᵐ[dx Ω]
      Dx i (T.adjoint a h t s (P a u)) - Dx i (T.adjoint a h t s (P a v)))

section Limits

variable {R C : ℝ≥0∞} {z : ℕ → Field}

/-- A bounded subtractive map to the dual space is continuous when paired
with the datum. The bound also gives integrability before splitting the integral. -/
private theorem pairing_limit (hc : q.HolderConjugate p)
    (hf : MemLp f (ENNReal.ofReal q) (dx Ω)) (hg : MemLp g R (dx Ω))
    (hz : ∀ n, MemLp (z n) R (dx Ω))
    (hlim : Tendsto (fun n => eLpNorm (z n - g) R (dx Ω)) atTop (𝓝 0))
    (A : Field → Field) (hC : C < ⊤)
    (hb : ∀ u, MemLp u R (dx Ω) → eLpNorm (A u) (ENNReal.ofReal p) (dx Ω) ≤
      C * eLpNorm u R (dx Ω))
    (hsub : ∀ n, A (z n - g) =ᵐ[dx Ω] A (z n) - A g) :
    Tendsto (fun n => pairing Ω f (A (z n))) atTop (𝓝 (pairing Ω f (A g))) := by
  let := hc.ennrealOfReal
  have hfin (u) (hu : MemLp u R (dx Ω)) :=
    (hb u hu).trans_lt (ENNReal.mul_lt_top hC hu.eLpNorm_lt_top)
  have hint (u) (hu : MemLp u R (dx Ω)) :
      Integrable (fun y => inner ℝ (f y) (A u y)) (dx Ω) :=
    Finn.Tested.integrable_inner hf
      ((memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hc.symm.pos).ne').mpr (hfin u hu))
  have ht := ENNReal.Tendsto.const_mul (a := eLpNorm f (ENNReal.ofReal q) (dx Ω) * C)
    hlim (.inr (ENNReal.mul_lt_top hf.eLpNorm_lt_top hC).ne)
  rw [mul_zero] at ht
  rw [tendsto_iff_eNorm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro n
  have he : pairing Ω f (A (z n)) - pairing Ω f (A g) = pairing Ω f (A (z n - g)) := by
    unfold pairing
    rw [← integral_sub (hint _ (hz n)) (hint g hg)]
    apply integral_congr_ae
    filter_upwards [hsub n] with y hy
    rw [hy, Pi.sub_apply, inner_sub_right]
  dsimp only
  rw [he, mul_assoc]
  exact (pairing_le hc hf (hfin _ ((hz n).sub hg))).trans
    (mul_le_mul_right (hb _ ((hz n).sub hg)) _)

/-- Integrate the two columns separately, using the gradient bound to
justify the finite sum for both the truncated and the limiting tests. -/
private theorem stress_limit (hc : q.HolderConjugate p) {F : Force}
    (hF : MemLp F (ENNReal.ofReal q) (dx Ω)) (hg : MemLp g R (dx Ω))
    (hz : ∀ n, MemLp (z n) R (dx Ω))
    (hlim : Tendsto (fun n => eLpNorm (z n - g) R (dx Ω)) atTop (𝓝 0))
    (A : Field → Field) (hC : C < ⊤)
    (hb : ∀ u, MemLp u R (dx Ω) → tensorNorm Ω (grad (A u)) (ENNReal.ofReal p) ≤
      C * eLpNorm u R (dx Ω))
    (hsub : ∀ n i, Dx i (A (z n - g)) =ᵐ[dx Ω] Dx i (A (z n)) - Dx i (A g)) :
    Tendsto (fun n => -(∫ y, pair (F y) (grad (A (z n)) y) ∂dx Ω)) atTop
      (𝓝 (-(∫ y, pair (F y) (grad (A g) y) ∂dx Ω))) := by
  let := hc.ennrealOfReal
  have hcol (i : Fin 2) (u) (hu : MemLp u R (dx Ω)) :=
    (dx_norm_le i _ _ _).trans (hb u hu)
  have he (u) (hu : MemLp u R (dx Ω)) :
      (∫ y, pair (F y) (grad (A u) y) ∂dx Ω) =
        ∑ i, pairing Ω (fun y => F y i) (Dx i (A u)) := by
    unfold pair grad pairing
    refine integral_finsetSum _ fun i _ =>
      Finn.Tested.integrable_inner (q := ENNReal.ofReal p) (hF.eval i) ?_
    exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hc.symm.pos).ne').mpr
      ((hcol i u hu).trans_lt (ENNReal.mul_lt_top hC hu.eLpNorm_lt_top))
  simp_rw [he g hg, fun n => he _ (hz n)]
  exact (tendsto_finsetSum Finset.univ fun i _ =>
    pairing_limit hc (hF.eval i) hg hz hlim (fun u => Dx i (A u)) hC (hcol i)
      (fun n => hsub n i)).neg

end Limits

/-- Extend the diagonal identities using only the two low smoothing bounds,
bounded projection and subtraction on projected tests. -/
theorem duality_of_low (hp : Helmholtz K P) (hl : Low K T) (hG : LowGradient K T)
    (hsub : ProjectedSub K T P) (hd : Diagonal K T P) : Duality K T P := by
  intro a ha h hh s t hst q hq r hqr g Ω hg
  have hq₁ := one_lt_two.trans_le hq
  have hc := Real.HolderConjugate.conjExponent hq₁
  have hr := (Real.HolderConjugate.conjExponent (hq₁.trans_le hqr)).symm
  have hle := conj_anti hq₁ hqr
  have h₂ := conj_le_two hq
  have ht := sub_pos.mpr hst
  obtain ⟨z, htest, hz, hlim, hleft⟩ := test_truncations hr.pos hg
    (ENNReal.ofReal (Real.conjExponent q))
  have he (n : ℕ) := hd a ha h hh s t hst q hq _ (htest n)
  have hdiff (n : ℕ) := hsub a ha h hh s t hst _ hr.lt (hle.trans h₂) _ _ (hz n) hg
  obtain ⟨D, _, hD⟩ := hp _ hr.lt
  constructor
  · intro b f hf hi
    obtain ⟨A, _, hb⟩ := hl (!b) _ ht _ hr.lt _ hle h₂
    let M := ENNReal.ofReal (A * decay (t-s) (Real.conjExponent r)
      (ENNReal.ofReal (Real.conjExponent q)) 0)
    have htime : -s - -t = t-s := by ring
    have hbound (u) (hu : MemLp u (ENNReal.ofReal (Real.conjExponent r)) (dx Ω)) :
        eLpNorm (flow T (!b) a h (-s) (-t) (P a u))
          (ENNReal.ofReal (Real.conjExponent q)) (dx Ω) ≤
          M * ENNReal.ofReal D * eLpNorm u (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) := by
      obtain ⟨hm, hsol, hnorm⟩ := hD a ha u hu
      have H := hb a ha h hh (-t) (-s) (by rw [htime]; exact ⟨ht, le_rfl⟩)
        _ ⟨hm, hsol⟩
      rw [htime] at H
      rw [mul_assoc]
      exact H.trans (mul_le_mul_right hnorm _)
    obtain ⟨hi', hl'⟩ := hleft _ hi
    have hright := pairing_limit hc hf.1 hg hz hlim
      (fun u => flow T (!b) a h (-s) (-t) (P a u))
      (show M * ENNReal.ofReal D < ⊤ from ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top) hbound (fun n => (hdiff n).1 (!b))
    exact tendsto_nhds_unique hl' (hright.congr fun n => ((he n).1 b f hf (hi' n)).symm)
  · intro F hF hi
    obtain ⟨A, _, hb⟩ := hG _ ht _ hr.lt _ hle h₂
    let M := ENNReal.ofReal (A * decay (t-s) (Real.conjExponent r)
      (ENNReal.ofReal (Real.conjExponent q)) (1/2))
    have hbound (u) (hu : MemLp u (ENNReal.ofReal (Real.conjExponent r)) (dx Ω)) :
        tensorNorm Ω (grad (T.adjoint a h t s (P a u))) (ENNReal.ofReal (Real.conjExponent q)) ≤
          M * ENNReal.ofReal D * eLpNorm u (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) := by
      obtain ⟨hm, hsol, hnorm⟩ := hD a ha u hu
      rw [mul_assoc]
      exact (hb a ha h hh s t ⟨ht, le_rfl⟩ _ hm hsol).trans (mul_le_mul_right hnorm _)
    obtain ⟨hi', hl'⟩ := hleft _ hi
    have hright := stress_limit hc hF hg hz hlim (fun u => T.adjoint a h t s (P a u))
      (show M * ENNReal.ofReal D < ⊤ from ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top) hbound (fun n => (hdiff n).2)
    exact tendsto_nhds_unique hl' (hright.congr fun n => ((he n).2 F hF (hi' n)).symm)

/-! The low Volterra solution supplies the hypotheses of the extension
without any propagation or composition assumption on the evolved fields. -/

/-- Both orientations of low smoothing follow from the same velocity
reconstruction with a signed drift. -/
theorem low (hs : Stokes K T) (hp : Helmholtz K P) (L : LowStokes K T P)
    (hr : LowRep K T P) : Low K T := by
  intro b k hk q hq r hqr hr₂
  let := exponent_fact hq
  obtain ⟨C, hC, hb⟩ := Inputs.reconstruct_bound_r hs hp hq hqr hr₂ hk false
  refine ⟨C, hC, ?_⟩
  intro a ha h hh s t ht f hf
  let D := L.inputs hs hp ha hq (hqr.trans hr₂)
  have hd := signed_drift hh b s
  have he := hr a q D b h hh s (t-s) ht.1 f hf
  rw [add_sub_cancel] at he
  have H := hb D hd hf (D.solution_spec hd hf).1 0 (t-s) ht
  exact (eLpNorm_congr_ae he).le.trans H

/-- In the derivative reconstruction the reflected clock gives precisely
the adjoint gradient at the original endpoints. -/
theorem lowGradient (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P) :
    LowGradient K T := by
  intro k hk q hq r hqr hr₂
  let := exponent_fact hq
  obtain ⟨C, hC, hb⟩ := Inputs.reconstruct_bound_r hs hp hq hqr hr₂ hk true
  refine ⟨C+C, add_pos hC hC, ?_⟩
  intro a ha h hh s t ht f hm hsol
  let D := L.inputs hs hp ha hq (hqr.trans hr₂)
  have hd := signed_drift hh true (-t)
  have hf : Good (exterior K a) q f := ⟨hm, hsol⟩
  have hcol (i : Fin 2) :
      eLpNorm (Dx i (T.adjoint a h t s f)) (ENNReal.ofReal r) (dx (exterior K a)) ≤
        ENNReal.ofReal (C * decay (t-s) q (ENNReal.ofReal r) (1/2)) *
          eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
    have he := component_eq hK hi hr D hh true (-t) ht.1 hf true i
    simp only [flow, component, ↓reduceIte, neg_neg, show -(-t+(t-s)) = s by ring] at he
    have H := hb D hd hf (D.solution_spec hd hf).1 i (t-s) ht
    exact (eLpNorm_congr_ae he).le.trans H
  refine (grad_norm_le _ _ (exponent_fact (hq.trans_le hqr)).out).trans
    ((add_le_add (hcol 0) (hcol 1)).trans ?_)
  have hdec := decay_pos ht.1 q (ENNReal.ofReal r) (1/2)
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- The Volterra equation with a fixed kernel is closed under subtraction
of solutions, including the bound at the initial singularity. -/
private theorem solution_sub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℝ → ℝ → Y →L[ℝ] Y} {u v w x y : ℝ → Y}
    (hx : VolterraSolve.Solution A u x) (hy : VolterraSolve.Solution A v y)
    (hw : ∀ t : ℝ, 0 < t → w t = u t - v t) :
    VolterraSolve.Solution A w (x - y) := by
  refine ⟨hx.meas.sub hy.meas, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨M, hM, hm⟩ := hx.bound k hk
    obtain ⟨N, hN, hn⟩ := hy.bound k hk
    refine ⟨M+N, add_pos hM hN, ?_⟩
    intro t ht
    have ht' := ht.1
    refine (mul_le_mul_of_nonneg_left (norm_sub_le (x t) (y t)) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hm t ht) (hn t ht)
  · intro t ht
    simp only [Pi.sub_apply, map_sub]
    exact (hx.integrable t ht).sub (hy.integrable t ht)
  · intro t ht
    simp only [Pi.sub_apply, map_sub, integral_sub (hx.integrable t ht) (hy.integrable t ht)]
    rw [hx.eqn t ht, hy.eqn t ht, hw t ht]
    abel

section Projected

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)
include D

private theorem good_projected (hf : MemLp f (ENNReal.ofReal q) (dx (exterior K a))) :
    Good (exterior K a) q (P a f) := by
  obtain ⟨_, _, hP⟩ := D.helmholtz q D.lower
  obtain ⟨hm, hs, _⟩ := hP a D.scale f hf
  exact ⟨hm, hs⟩

/-- Pass from the original field to its Lᵠ representative inside the
projected Stokes action. The lag law makes this independent of the choice
of representative without requiring pointwise linearity of P. -/
private theorem free_op (L : LowStokes K T P)
    (hf : MemLp f (ENNReal.ofReal q) (dx (exterior K a)))
    (j : Bool) (i : Fin 2) (ht : 0 < t) :
    free K T a q j i (P a f) t = D.op j i t (hf.toLp f) := by
  apply Lp.ext
  have he := L.lag a D.scale q D.lower D.upper 0 t ht _ _ hf hf.coeFn_toLp.symm j i
  rw [sub_zero] at he
  exact (free_ae D.stokes D.lower D.upper D.scale (good_projected D hf) ht j i).trans
    (he.trans (D.op_ae ht j i _).symm)

private theorem free_sub (L : LowStokes K T P)
    (hf : MemLp f (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal q) (dx (exterior K a)))
    (j : Bool) (i : Fin 2) (ht : 0 < t) :
    free K T a q j i (P a (f - g)) t =
      free K T a q j i (P a f) t - free K T a q j i (P a g) t := by
  rw [free_op D L (hf.sub hg) j i ht, free_op D L hf j i ht, free_op D L hg j i ht,
    MemLp.toLp_sub, map_sub]

/-- Use uniqueness at positive times to subtract the first derivatives,
then subtract each of the three reconstruction formulas. -/
theorem reconstruct_sub (L : LowStokes K T P) (hd : Drift d)
    (hf : MemLp f (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal q) (dx (exterior K a)))
    (j : Bool) (i : Fin 2) (ht : 0 < t) :
    D.reconstruct d (P a (f - g)) (D.solution d (P a (f - g))) j i t =
      D.reconstruct d (P a f) (D.solution d (P a f)) j i t -
      D.reconstruct d (P a g) (D.solution d (P a g)) j i t := by
  have hu := good_projected D hf
  have hv := good_projected D hg
  have hx := (D.solution_spec hd hu).1
  have hy := (D.solution_spec hd hv).1
  have he := D.eq_solution hd (good_projected D (hf.sub hg))
    (solution_sub hx hy (fun _ h => free_sub D L hf hg true 0 h))
  unfold Inputs.reconstruct
  rw [free_sub D L hf hg j i ht, add_sub_add_comm,
    ← integral_sub (D.integrable hd hu hx j i ht) (D.integrable hd hv hy j i ht)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu'
  rw [← he hu'.1, Pi.sub_apply, map_sub]

end Projected

/-- Subtraction for both projected reverse flows and for the projected
adjoint derivatives follows from the low Stokes laws. -/
theorem projectedSub (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P) :
    ProjectedSub K T P := by
  intro a ha h hh s t hst p hp₁ hp₂ u v Ω hu hv
  let := exponent_fact hp₁
  let D := L.inputs hs hp ha hp₁ hp₂
  have ht := sub_pos.mpr hst
  have hcomp (b j : Bool) (i : Fin 2) :
      component j i (flow T b a h (-s) (-t) (P a (u - v))) =ᵐ[dx Ω]
        component j i (flow T b a h (-s) (-t) (P a u)) -
        component j i (flow T b a h (-s) (-t) (P a v)) := by
    have he (w) (hw : MemLp w (ENNReal.ofReal p) (dx Ω)) :=
      component_eq hK hi hr D hh b (-t) ht (good_projected D hw) j i
    simp only [show -t + (t-s) = -s by ring] at he
    have hdiff := he _ (hu.sub hv)
    rw [reconstruct_sub D L (signed_drift hh b (-t)) hu hv j i ht] at hdiff
    exact hdiff.trans ((Lp.coeFn_sub _ _).trans ((he _ hu).symm.sub (he _ hv).symm))
  refine ⟨fun b => hcomp b false 0, fun i => ?_⟩
  simpa only [component, flow, ↓reduceIte, neg_neg] using hcomp true true i

/-- The full finite-exponent duality in the window lemma follows from its
diagonal for q ≥ 2 and the low Volterra construction alone. -/
theorem duality (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (hd : Diagonal K T P) : Duality K T P :=
  duality_of_low hp (low hs hp L hr) (lowGradient hK hs hp L hi hr)
    (projectedSub hK hs hp L hi hr) hd

end Finn.DuhamelOff
