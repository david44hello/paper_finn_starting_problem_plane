-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraTopBridge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraTop
open Window

/-! Restart at q > 2. Test the earlier history against an adjoint Stokes
orbit to propagate its integral. The translated equation is then identified
by uniqueness. We use time invariance only at zero drift. -/

variable {K : Set Plane} {T : Evolution} {P : Projection}
  {a q u t s : ℝ} {f g : Field} {d : Speed}

structure Autonomous (K : Set Plane) (T : Evolution) : Prop where
  forward : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ q : ℝ, 2 < q → ∀ s t : ℝ, s < t →
    ∀ f, Good (exterior K a) q f →
      T.forward a 0 t s f =ᵐ[dx (exterior K a)] T.forward a 0 (t-s) 0 f
  columns : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ q : ℝ, 2 < q → ∀ s t : ℝ, s < t →
    ∀ f : Field, MemLp f (ENNReal.ofReal q) (dx (exterior K a)) →
      T.divergence a 0 t s (column f) =ᵐ[dx (exterior K a)]
        T.divergence a 0 (t-s) 0 (column f)

theorem Autonomous.column_lag (H : Autonomous K T) (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hq : 2 < q)
    (t s : ℝ) (x : X (exterior K a) q) :
    columnOp K T a q t s x = columnOp K T a q (t-s) 0 x := by
  by_cases h : s < t
  · rw [columnOp, columnOp, ite_eq_left h, ite_eq_left (sub_pos.mpr h)]
    have he := H.columns a ha q hq s t h x (Lp.memLp x)
    by_cases hm : MemLp (T.divergence a 0 t s (column x)) (ENNReal.ofReal q) (dx (exterior K a))
    · exact Lp.ext ((pack_ae hm).trans (he.trans (pack_ae (hm.ae_eq he)).symm))
    · have hm' : ¬MemLp (T.divergence a 0 (t-s) 0 (column x))
          (ENNReal.ofReal q) (dx (exterior K a)) := fun h' => hm (h'.ae_eq he.symm)
      rw [pack, pack, dite_eq_right hm, dite_eq_right hm']
  · simp [columnOp, h]

/-- With time invariance, only single-time strong operator measurability
is needed for the column family. -/
theorem Autonomous.stronglyMeasurable (H : Autonomous K T)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (x : X (exterior K a) q) (hx : StronglyMeasurable (fun r => columnOp K T a q r 0 x)) :
    StronglyMeasurable (fun p : ℝ × ℝ => columnOp K T a q p.1 p.2 x) := by
  convert hx.comp_measurable (measurable_fst.sub measurable_snd) using 1
  exact funext fun p => H.column_lag ha hq _ _ _

private theorem split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : 0 < u) (ht : 0 < t) {F : ℝ → E} (hi : IntegrableOn F (Ioo 0 (u+t))) :
    IntegrableOn (fun r => F (u+r)) (Ioo 0 t) ∧
    (∫ r in Ioo 0 (u+t), F r) =
      (∫ r in Ioo 0 u, F r) + ∫ r in Ioo 0 t, F (u+r) := by
  have hut := lt_add_of_pos_right u ht
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).mpr
    (hi.mono_set (Ioo_subset_Ioo_right hut.le))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hut.le).mpr
    (hi.mono_set (Ioo_subset_Ioo_left hu.le))
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
    simpa only [sub_self, add_sub_cancel_left] using h₂.comp_add_left u
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (add_pos hu ht).le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_add_left F, add_zero,
      intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

namespace Inputs

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)
  {v : ℝ → X (exterior K a) q}

private theorem forward_test (D : Inputs K T P a q) (hst : s < t)
    (hf : Good (exterior K a) q f)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    pairing (exterior K a) (T.forward a 0 t s f) g =
      pairing (exterior K a) f (T.forward a 0 t s (P a g)) := by
  have hq := one_lt_two.trans D.high
  let := (Real.HolderConjugate.conjExponent hq).ennrealOfReal
  obtain ⟨_, _, h⟩ := D.laws.diagonal D.high
  have hm := (memLp_iff_eLpNorm_of_ne_zero
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)).ne').mpr
      (((h a D.scale s t hst f hf.1).1 hf.2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top))
  have hi := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hm hg)
  have h0 : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have he := (D.laws.duality a D.scale 0 h0 s t hst q D.high.le q le_rfl g hg).1 false f hf hi
  simpa only [flow, Bool.false_eq_true, ↓reduceIte, Bool.not_false, neg_neg, frozen] using he

private theorem pair_eq {Ω : Set Plane} {w z : Field} (he : w =ᵐ[dx Ω] z) (g : Field) :
    pairing Ω w g = pairing Ω z g :=
  integral_congr_ae (he.mono fun _ h => by dsimp; rw [h])

/-- The part of the history through u is exactly the free evolution
from the velocity at u. Only the *linear* Stokes duality is used here. -/
theorem history (H : Autonomous K T) (hf : Good (exterior K a) q f) (hv : D.Solves d f v)
    (hu : 0 < u) (ht : 0 < t) (hg : Good (exterior K a) q g)
    (he : ⇑(v u) =ᵐ[dx (exterior K a)] g) :
    free K T a q g t = free K T a q f (u+t) +
      ∫ r in Ioo 0 u, D.kernel d (u+t) r (v r) := by
  have hut := lt_add_of_pos_right u ht
  have hq := one_lt_two.trans D.high
  have h0 : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  apply ext_of_observe hq
  intro φ hφ
  have hqp := Real.HolderConjugate.conjExponent hq
  obtain ⟨_, _, hP⟩ := D.laws.helmholtz _ hqp.symm.lt
  obtain ⟨hp, hsol, _⟩ := hP a D.scale φ hφ
  obtain ⟨_, _, hS⟩ := D.laws.stokes.1 false _ hqp.symm.lt _ le_rfl (conj_le_two D.high.le)
  let z := T.forward a 0 (u+t) u (P a φ)
  have hz : MemLp z (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hqp.symm.pos).ne').mpr
      ((hS a D.scale u (u+t) hut _ hp hsol).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.eLpNorm_lt_top))
  have he₁ := H.forward a D.scale q D.high u (u+t) hut g hg
  rw [add_sub_cancel_left] at he₁
  have he₂ : T.forward a 0 (u+t) 0 f =ᵐ[dx (exterior K a)]
      T.forward a 0 (u+t) u (T.forward a 0 u 0 f) :=
    (D.laws.composition.1 false q hq a D.scale 0 h0 0 u hu f hf).2.2 _ hut
  have hfree : Good (exterior K a) q (T.forward a 0 u 0 f) :=
    ⟨(Lp.memLp _).ae_eq (D.laws.free_ae D.high D.scale hf hu),
      (D.laws.composition.1 false q hq a D.scale 0 h0 0 u hu f hf).2.1⟩
  have hi := (hv.integrable _ (add_pos hu ht)).mono_set (Ioo_subset_Ioo_right hut.le)
  rw [observe_ae hq hφ (D.laws.free_ae D.high D.scale hg ht), ← pair_eq he₁,
    D.forward_test hut hg hφ, ← observe_ae hq hz he, hv.eqn u hu, map_add, map_add,
    observe_ae hq hz (D.laws.free_ae D.high D.scale hf hu),
    observe_ae hq hφ (D.laws.free_ae D.high D.scale hf (add_pos hu ht)), pair_eq he₂,
    D.forward_test hut hfree hφ, ← (observe hq hz).integral_comp_comm (hv.integrable u hu),
    ← (observe hq hφ).integral_comp_comm hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hF := (column_size _ _ _ (Lp.memLp (v r))).1
  obtain ⟨_, hs, hprop⟩ := D.laws.composition.2 q D.high.le a D.scale 0 h0 r u hr.2 _ hF
  have hgood : Good (exterior K a) q (T.divergence a 0 u r (column (v r))) :=
    ⟨D.laws.column_mem D.high D.scale hr.2 (Lp.memLp _), hs⟩
  rw [kernel_apply, kernel_apply, map_smul, map_smul,
    observe_ae hq hz (D.op_ae hr.2 (x := v r) EventuallyEq.rfl),
    observe_ae hq hφ (D.op_ae (hr.2.trans hut) (x := v r) EventuallyEq.rfl)]
  have hcol : T.divergence a 0 (u+t) r (column (v r)) =ᵐ[dx (exterior K a)]
      T.forward a 0 (u+t) u (T.divergence a 0 u r (column (v r))) := hprop _ hut
  rw [pair_eq hcol, D.forward_test hut hgood hφ]

private theorem shift_integral (H : Autonomous K T) (hv : D.Solves d f v)
    (hu : 0 < u) (ht : 0 < t) :
    let J := fun r => D.kernel (fun x => d (u+x)) t r (v (u+r))
    IntegrableOn J (Ioo 0 t) ∧
      (∫ r in Ioo 0 (u+t), D.kernel d (u+t) r (v r)) =
        (∫ r in Ioo 0 u, D.kernel d (u+t) r (v r)) + ∫ r in Ioo 0 t, J r := by
  have he : (fun r => D.kernel d (u+t) (u+r) (v (u+r))) =
      fun r => D.kernel (fun x => d (u+x)) t r (v (u+r)) := by
    funext r
    change d (u+r) • columnOp K T a q (u+t) (u+r) (v (u+r)) =
      d (u+r) • columnOp K T a q t r (v (u+r))
    rw [H.column_lag D.scale D.high (u+t) (u+r), H.column_lag D.scale D.high t r,
      add_sub_add_left_eq_sub]
  have h := split hu ht (hv.integrable _ (add_pos hu ht))
  rw [he] at h
  exact h

/-- Translating the velocity gives an actual solution with the new datum,
including the weighted bound and Bochner integrability. -/
theorem shift_solves (H : Autonomous K T) (hf : Good (exterior K a) q f)
    (hv : D.Solves d f v) (hu : 0 < u) (hg : Good (exterior K a) q g)
    (he : ⇑(v u) =ᵐ[dx (exterior K a)] g) :
    D.Solves (fun r => d (u+r)) g (fun r => v (u+r)) := by
  refine ⟨hv.meas.comp_measurable (measurable_const.add measurable_id), ?_,
    fun t ht => (D.shift_integral H hv hu ht).1, ?_⟩
  · intro k hk
    obtain ⟨M, hM, hb⟩ := hv.bound (u+k) (add_pos hu hk)
    refine ⟨M, hM, ?_⟩
    intro t ht
    have ht' : u+t ∈ Ioc 0 (u+k) := ⟨add_pos hu ht.1, add_le_add_right ht.2 _⟩
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le
      (le_add_of_nonneg_left hu.le) (by norm_num : (0:ℝ) ≤ 1/2)) (norm_nonneg _)).trans (hb _ ht')
  · intro t ht
    rw [hv.eqn _ (add_pos hu ht), (D.shift_integral H hv hu ht).2,
      D.history H hf hv hu ht hg he, add_assoc]

theorem restart (H : Autonomous K T) (hd : Drift d) (hf : Good (exterior K a) q f)
    (hv : D.Solves d f v) (hu : 0 < u) (hg : Good (exterior K a) q g)
    (he : ⇑(v u) =ᵐ[dx (exterior K a)] g) (ht : 0 < t) :
    v (u+t) = D.solution (fun r => d (u+r)) g t :=
  D.eq_solution ⟨hd.1.comp (measurable_const.add measurable_id), fun _ => hd.2 _⟩ hg
    (D.shift_solves H hf hv hu hg he) ht

end Inputs

/-- The high velocity part of Window.Composition in either direction.
Only the zero-speed family has an assumed propagation law. -/
theorem propagates (hs : Stokes K T) (hp : Helmholtz K P)
    (H : HighStokes K T P) (hr : HighRep K T P) (hauto : Autonomous K T)
    (b : Bool) (hq : 2 < q) : Propagates K T (velocity T b) b q := by
  intro a ha h hh s t hst f hf
  let := exponent_fact (one_lt_two.trans hq)
  have D := H.inputs hs hp ha hq
  let V := fun r => flow T b a h (s+r) s f
  let d := fun r => signedSpeed b h (s+r)
  have hd : Drift d := signed_drift hh b s
  have hv := (D.solution_spec hd hf).1
  have he (r : ℝ) (hpos : 0 < r) :
      ⇑(D.solution d f r) =ᵐ[dx (exterior K a)] V r :=
    (hr a q D b h hh s r hpos f hf).symm
  have hu := sub_pos.mpr hst
  have hg := D.good hf hv he hu
  have he' := he (t-s) hu
  simp only [V, add_sub_cancel] at hg he'
  refine ⟨hg.1.aestronglyMeasurable, hg.2, ?_⟩
  intro t' ht'
  have h₁ := he (t'-s) (sub_pos.mpr (hst.trans ht'))
  have h₂ := hr a q D b h hh t (t'-t) (sub_pos.mpr ht') _ hg
  have hshift := D.restart hauto hd hf hv hu hg he' (sub_pos.mpr ht')
  have hd' : (fun r => d (t-s+r)) = fun r => signedSpeed b h (t+r) := by
    funext r
    unfold d
    rw [← add_assoc, add_sub_cancel]
  rw [hd', show t-s+(t'-t) = t'-s by ring] at hshift
  simp only [V, add_sub_cancel] at h₁ h₂
  rw [hshift] at h₁
  exact h₁.symm.trans h₂.symm

end Finn.VolterraTop
