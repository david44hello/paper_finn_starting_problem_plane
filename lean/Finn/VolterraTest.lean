-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraSpace

open Window

/-! ## Tests at higher output exponents in the low-exponent construction

Truncate a dual test in amplitude and on sets of finite measure. The
pairing with the reconstructed field converges by the integrability
required in `Window.Tested`. For the time integral we use the Stokes
bound at the target exponent and the diagonal bound for Y.
-/

variable {Ω : Set Plane} {t r : ℝ} {v w g : Field} {d : Speed} {G : Flow}

private theorem test_cuts (hg : AEStronglyMeasurable g (dx Ω)) (p : ℝ≥0∞) :
    ∃ S : ℕ → Set Plane, (∀ n, MeasurableSet (S n)) ∧
      (∀ y, ∀ᶠ n in atTop, y ∈ S n) ∧ ∀ n, MemLp ((S n).indicator g) p (dx Ω) := by
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  let S (n : ℕ) := spanningSets (dx Ω) n ∩ {y | ‖hg.mk g y‖ ≤ (n : ℝ)}
  have hm (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_spanningSets _ _).inter
      (measurableSet_le hg.stronglyMeasurable_mk.measurable.norm measurable_const)
  refine ⟨S, hm, fun y => ?_, fun n => ?_⟩
  · exact (eventually_mem_spanningSets (dx Ω) y).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖hg.mk g y‖))
  · rw [memLp_indicator_iff_restrict (hm n).nullMeasurableSet]
    have : IsFiniteMeasure ((dx Ω).restrict (S n)) := by
      refine isFiniteMeasure_restrict.mpr (ne_of_lt ?_)
      exact (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top (dx Ω) n)
    apply MemLp.of_bound hg.restrict (n : ℝ)
    filter_upwards [ae_restrict_mem (hm n), ae_restrict_of_ae hg.ae_eq_mk] with y hy he
    rw [he]
    exact hy.2

private theorem cut_integrable {s : Set Plane} (hs : MeasurableSet s)
    (hi : Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω)) :
    Integrable (fun y => inner ℝ (v y) (s.indicator g y)) (dx Ω) := by
  refine (hi.indicator hs).congr (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ s <;> simp [hy]

private theorem pairing_limit {S : ℕ → Set Plane} (hs : ∀ n, MeasurableSet (S n))
    (hS : ∀ y, ∀ᶠ n in atTop, y ∈ S n)
    (hi : Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω)) :
    Tendsto (fun n => pairing Ω v ((S n).indicator g)) atTop (𝓝 (pairing Ω v g)) := by
  unfold pairing
  refine tendsto_integral_of_dominated_convergence (fun y => ‖inner ℝ (v y) (g y)‖)
    (fun n => (cut_integrable (hs n) hi).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    apply ae_of_all
    intro y
    by_cases hy : y ∈ S n <;> simp [hy]
  · apply ae_of_all
    intro y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hS y] with n hn
    rw [indicator_of_mem hn]

private theorem inner_integrable {p : ℝ} (hrp : r.HolderConjugate p)
    (hv : MemLp v (ENNReal.ofReal r) (dx Ω)) (hg : MemLp g (ENNReal.ofReal p) (dx Ω)) :
    Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω) := by
  let := hrp.ennrealOfReal
  exact memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hv hg)

private theorem drift_pair_le {p : ℝ} {B N : ℝ≥0∞} (hc : r.HolderConjugate p)
    (hd : Drift d) (u : ℝ) (hv : MemLp v (ENNReal.ofReal r) (dx Ω))
    (hb : eLpNorm v (ENNReal.ofReal r) (dx Ω) ≤ B)
    (hg : eLpNorm g (ENNReal.ofReal p) (dx Ω) ≤ N) (hn : N < ⊤) :
    ‖d u * pairing Ω v g‖ₑ ≤ B * N := by
  have hdu : ‖d u‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (hd.2 u)
  rw [eNorm_mul]
  refine (mul_le_of_le_one_left (by positivity) hdu).trans ?_
  exact (pairing_le hc hv (hg.trans_lt hn)).trans
    ((mul_le_mul_left hb _).trans (mul_le_mul_right hg _))

/-- A measurable integrable majorant at the desired exponent suffices to
extend the identity. In particular no strong measurability of G with values
in the higher L^r space is required. -/
private theorem extend_tested {p : ℝ≥0∞} {B : ℝ → ℝ≥0∞}
    (he : Window.Tested Ω p t v w d G) (hd : Drift d) (hr : 1 < r)
    (hw : MemLp w (ENNReal.ofReal r) (dx Ω))
    (hG : ∀ u ∈ Ioo 0 t, eLpNorm (G u) (ENNReal.ofReal r) (dx Ω) ≤ B u)
    (hm : Measurable B) (hb : (∫⁻ u in Ioo 0 t, B u) < ⊤) :
    Window.Tested Ω (ENNReal.ofReal (Real.conjExponent r)) t v w d G := by
  intro g hg hi
  have hc := Real.HolderConjugate.conjExponent hr
  obtain ⟨S, hs, hS, hp⟩ := test_cuts hg.aestronglyMeasurable p
  let z (n : ℕ) := (S n).indicator g
  let F (x : Field) (u : ℝ) := d u * pairing Ω (G u) x
  have hcut (n : ℕ) : IntegrableOn (F (z n)) (Ioo 0 t) ∧
      pairing Ω v (z n) = pairing Ω w (z n) + ∫ u in Ioo 0 t, F (z n) u :=
    he _ (hp n) (cut_integrable (hs n) hi)
  let ν := volume.restrict (Ioo 0 t)
  have hGm : ∀ᵐ u ∂ν, MemLp (G u) (ENNReal.ofReal r) (dx Ω) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_lt_top' hm.aemeasurable hb.ne]
      with u hu hbu
    exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hc.pos).ne').mpr
      ((hG u hu).trans_lt hbu)
  have hlim : ∀ᵐ u ∂ν, Tendsto (fun n => F (z n) u) atTop (𝓝 (F g u)) := by
    filter_upwards [hGm] with u hu
    exact tendsto_const_nhds.mul (pairing_limit hs hS (inner_integrable hc hu hg))
  let N := eLpNorm g (ENNReal.ofReal (Real.conjExponent r)) (dx Ω)
  have hn : N < ⊤ := hg.eLpNorm_lt_top
  let b (u : ℝ) := (B u * N).toReal
  have hbi : Integrable b ν := by
    apply integrable_toReal_of_lintegral_ne_top (f := fun u => B u * N)
      (hm.mul measurable_const).aemeasurable
    rw [lintegral_mul_const' _ _ hn.ne]
    exact (ENNReal.mul_lt_top hb hn).ne
  have hdom (n : ℕ) : ∀ᵐ u ∂ν, ‖F (z n) u‖ ≤ b u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hGm, ae_lt_top' hm.aemeasurable hb.ne]
      with u hu hgu hbu
    have hzn : eLpNorm (z n) (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) ≤ N :=
      eLpNorm_indicator_le _ (hs n).nullMeasurableSet
    rw [← toReal_eNorm]
    apply ENNReal.toReal_mono (ENNReal.mul_lt_top hbu hn).ne
    exact drift_pair_le hc hd u hgu (hG u hu) hzn hn
  have hmeas (n : ℕ) : AEStronglyMeasurable (F (z n)) ν := (hcut n).1.1
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim,
    hasFiniteIntegral_of_dominated_convergence hbi.2 hdom hlim⟩, ?_⟩
  have htime := tendsto_integral_of_dominated_convergence b hmeas hbi hdom hlim
  have hw' := pairing_limit hs hS (inner_integrable hc hw hg)
  exact tendsto_nhds_unique (pairing_limit hs hS hi)
    ((hw'.add htime).congr (fun n => (hcut n).2.symm))

namespace Inputs

variable {K : Set Plane} {T : Evolution} {P : Projection} {a q k : ℝ}
  [Fact (1 ≤ ENNReal.ofReal q)] {f : Field} {Y : ℝ → X (exterior K a) q}

/-- A single majorant controls the raw Stokes fields at exponent r.
The constant is chosen before the scale, the drift, and the data. -/
private theorem higher_majorant (hs : Stokes K T) (hp : Helmholtz K P)
    (hq : 1 < q) (hqr : q ≤ r) (hr : r ≤ 2) (hk : 0 < k) (j : Bool) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ} (D : Inputs K T P a q) {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) q f → ∀ {Y}, D.Solves d f Y →
      ∀ i : Fin 2, ∀ t ∈ Ioc 0 k,
      let Ω := exterior K a
      ∃ B : ℝ → ℝ≥0∞, Measurable B ∧
        (∀ u ∈ Ioo 0 t,
          eLpNorm (component j i (T.forward a 0 (t-u) 0 (P a (Y u))))
            (ENNReal.ofReal r) (dx Ω) ≤ B u) ∧
        eLpNorm (component j i (T.forward a 0 t 0 f)) (ENNReal.ofReal r) (dx Ω) +
          (∫⁻ u in Ioo 0 t, B u) ≤ ENNReal.ofReal (L * decay t q (ENNReal.ofReal r) (loss j)) *
            eLpNorm f (ENNReal.ofReal q) (dx Ω) := by
  obtain ⟨C, hC, hS⟩ := hs.1 j q hq r hqr hr
  obtain ⟨H, hH, hP⟩ := hp q hq
  obtain ⟨M, hM, hsol⟩ := solution_bound hs hp hq (hqr.trans hr) hk
  let A := C + C*H
  have hA : 0 < A := by unfold A; positivity
  have h₁ : C ≤ A := le_add_of_nonneg_right (by positivity)
  have h₂ : C * H ≤ A := le_add_of_nonneg_left hC.le
  obtain ⟨he, he'⟩ := low_exponent j hq hqr hr
  obtain ⟨L, hL, hgain⟩ := duhamel_gain hk hA hM he he'
  refine ⟨L, hL, ?_⟩
  intro a D d hd f hf Y hY i t ht Ω
  let Z (s : ℝ) := decay s q (ENNReal.ofReal r) (loss j)
  have hcomp (x : Field) (hx : Good Ω q x) (s : ℝ) (hs' : 0 < s) :
      eLpNorm (component j i (T.forward a 0 s 0 x)) (ENNReal.ofReal r) (dx Ω) ≤
        ENNReal.ofReal (C * Z s) * eLpNorm x (ENNReal.ofReal q) (dx Ω) := by
    have h := hS a D.scale 0 s hs' x hx.1 hx.2
    rw [sub_zero] at h
    refine le_trans ?_ h
    cases j
    · exact le_rfl
    · exact dx_norm_le _ _ _ _
  let B (u : ℝ) := ENNReal.ofReal A * (ENNReal.ofReal (Z (t-u)) * ‖Y u‖ₑ)
  refine ⟨B, ?_, ?_, ?_⟩
  · have hm := hY.meas.eNorm
    unfold B Z decay
    fun_prop
  · intro u hu
    obtain ⟨hm, hσ, hbound⟩ := hP a D.scale _ (Lp.memLp (Y u))
    have hh := hcomp _ ⟨hm, hσ⟩ (t-u) (sub_pos.mpr hu.2)
    refine hh.trans ((mul_le_mul_right hbound _).trans ?_)
    unfold B
    rw [Lp.eNorm_def, ENNReal.ofReal_mul hC.le, ← mul_assoc, mul_right_comm (ENNReal.ofReal C),
      ← ENNReal.ofReal_mul hC.le, mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _
  · have h := hgain _ hf.1.eLpNorm_lt_top (fun u => ‖Y u‖ₑ) (hsol D hd hf hY) t ht
    refine le_trans ?_ h
    unfold B
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add ((hcomp f hf t ht.1).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁
        (decay_pos ht.1 _ _ _).le)) _)) le_rfl

variable (D : Inputs K T P a q)

/-- The low-exponent test identity in the form used by `Window.Formulas`,
with lag time for Stokes and the canonical representative of Y as input to P. -/
theorem tested_r (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (hqr : q ≤ r) (hr : r ≤ 2) (j : Bool) (i : Fin 2) (ht : 0 < t) :
    Window.Tested (exterior K a) (ENNReal.ofReal (Real.conjExponent r)) t
      (D.reconstruct d f Y j i t) (component j i (T.forward a 0 t 0 f)) d
      (fun u => component j i (T.forward a 0 (t-u) 0 (P a (Y u)))) := by
  obtain ⟨_, _, h⟩ := higher_majorant D.stokes D.helmholtz D.lower hqr hr ht j
  obtain ⟨B, hm, hG, hb⟩ := h D hd hf hY i t ⟨ht, le_rfl⟩
  have hfin := hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top)
  have hr' := D.lower.trans_le hqr
  exact extend_tested (D.tested_q hd hf hY j i ht) hd hr'
    ((memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hr')).ne').mpr
      ((le_add_right le_rfl).trans_lt hfin))
    hG hm ((le_add_left le_rfl).trans_lt hfin)

/-- Recover the off-diagonal estimate for the same L^q representative by
testing. The coefficient is uniform in the drift and the obstacle scale. -/
theorem reconstruct_bound_r (hs : Stokes K T) (hp : Helmholtz K P)
    (hq : 1 < q) (hqr : q ≤ r) (hr : r ≤ 2) (hk : 0 < k) (j : Bool) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : ℝ} (D : Inputs K T P a q) {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) q f → ∀ {Y}, D.Solves d f Y →
      ∀ i : Fin 2, ∀ t ∈ Ioc 0 k,
      let Ω := exterior K a
      eLpNorm (D.reconstruct d f Y j i t) (ENNReal.ofReal r) (dx Ω) ≤
        ENNReal.ofReal (L * decay t q (ENNReal.ofReal r) (loss j)) *
          eLpNorm f (ENNReal.ofReal q) (dx Ω) := by
  obtain ⟨L, hL, h⟩ := higher_majorant hs hp hq hqr hr hk j
  refine ⟨L, hL, ?_⟩
  intro a D d hd f hf Y hY i t ht Ω
  obtain ⟨B, hm, hG, hb⟩ := h D hd hf hY i t ht
  have hfin := hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top)
  have hB := (le_add_left le_rfl).trans_lt hfin
  have hc := Real.HolderConjugate.conjExponent (hq.trans_le hqr)
  have mem {z : Field} := (memLp_iff_eLpNorm_of_ne_zero (f := z) (μ := dx Ω)
    (ENNReal.ofReal_pos.mpr hc.pos).ne').mpr
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  refine le_trans ?_ hb
  apply norm_le_of_test hc (Lp.memLp _).aestronglyMeasurable
  intro g hg hi
  have he := (D.tested_r hd hf hY hqr hr j i ht.1 g hg hi).2
  rw [← pairing, he, add_mul, ← lintegral_mul_const' _ _ hg.eLpNorm_ne_top]
  refine (eNorm_add_le _ _).trans (add_le_add (pairing_le hc
    (mem ((le_add_right le_rfl).trans_lt hfin)) hg.eLpNorm_lt_top) ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_lt_top' hm.aemeasurable hB.ne]
    with u hu hbu
  exact drift_pair_le hc hd u (mem ((hG u hu).trans_lt hbu)) (hG u hu)
    le_rfl hg.eLpNorm_lt_top

theorem reconstruct_mem_r (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (hqr : q ≤ r) (hr : r ≤ 2) (j : Bool) (i : Fin 2) (ht : 0 < t) :
    MemLp (D.reconstruct d f Y j i t) (ENNReal.ofReal r) (dx (exterior K a)) := by
  obtain ⟨_, _, h⟩ := reconstruct_bound_r D.stokes D.helmholtz D.lower hqr hr ht j
  have hr' := (zero_lt_one.trans D.lower).trans_le hqr
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hr').ne').mpr
    ((h D hd hf hY i t ⟨ht, le_rfl⟩).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top))

end Inputs

end Finn.VolterraSpace
