-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.VolterraSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.InteriorFour

open Window VolterraSpace

/-! On a fixed exterior domain we apply the zero-speed derivative estimate
once to the Volterra equation for Y. The equation holds in L². Testing
recovers an L⁴ estimate for that same representative without assuming
that the integrand is strongly measurable with values in L⁴. -/

/-- Additional Stokes input for one scale and one finite time window.
Only the first spatial derivative at zero drift and solenoidal L² data
are needed. The constant may depend on both a and k. -/
def Stokes24 (K : Set Plane) (T : Evolution) (a k : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 k, ∀ f, Good (exterior K a) 2 f →
    eLpNorm (Dx 0 (T.forward a 0 t 0 f)) 4 (dx (exterior K a)) ≤
      ENNReal.ofReal (C * t ^ (-(3/4:ℝ))) * eLpNorm f 2 (dx (exterior K a))

variable {K Ω : Set Plane} {T : Evolution} {P : Projection} {a k t : ℝ}
  {d : Speed} {f g v w : Field} {G : Flow}

/- The diagonal test space need not contain an arbitrary L^(4/3) test.
These simultaneous cuts also preserve the pairing with v, for which
we initially know only scalar integrability. -/
private theorem cut_tests {p : ℝ≥0∞} (hg : MemLp g p (dx Ω)) (q : ℝ≥0∞) :
    ∃ z : ℕ → Field, (∀ n, MemLp (z n) q (dx Ω)) ∧
      (∀ n, eLpNorm (z n) p (dx Ω) ≤ eLpNorm g p (dx Ω)) ∧
      ∀ x : Field, Integrable (fun y => inner ℝ (x y) (g y)) (dx Ω) →
        (∀ n, Integrable (fun y => inner ℝ (x y) (z n y)) (dx Ω)) ∧
        Tendsto (fun n => pairing Ω x (z n)) atTop (𝓝 (pairing Ω x g)) := by
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  let m := hg.aestronglyMeasurable
  let S (n : ℕ) := spanningSets (dx Ω) n ∩ {y | ‖m.mk g y‖ ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (S n) := (measurableSet_spanningSets _ _).inter
    (measurableSet_le m.stronglyMeasurable_mk.measurable.norm measurable_const)
  refine ⟨fun n => (S n).indicator g, ?_,
    fun n => eLpNorm_indicator_le _ (hs n).nullMeasurableSet, ?_⟩
  · intro n
    rw [memLp_indicator_iff_restrict (hs n).nullMeasurableSet]
    have : IsFiniteMeasure ((dx Ω).restrict (S n)) := isFiniteMeasure_restrict.mpr
      ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top (dx Ω) n)).ne
    apply MemLp.of_bound m.restrict (n : ℝ)
    filter_upwards [ae_restrict_mem (hs n), ae_restrict_of_ae m.ae_eq_mk] with y hy he
    rw [he]
    exact hy.2
  · intro x hi
    have he (n : ℕ) : (fun y => inner ℝ (x y) ((S n).indicator g y)) =
        (S n).indicator (fun y => inner ℝ (x y) (g y)) := by
      funext y
      by_cases hy : y ∈ S n <;> simp [hy]
    refine ⟨fun n => by rw [he]; exact hi.indicator (hs n), ?_⟩
    have hmono : Monotone S := fun i j hij y hy =>
      ⟨monotone_spanningSets _ hij hy.1,
        le_trans (show ‖m.mk g y‖ ≤ (i : ℝ) from hy.2) (Nat.cast_le.mpr hij)⟩
    have hun : ⋃ n, S n = univ := by
      refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
      exact ((eventually_mem_spanningSets (dx Ω) y).and
        (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖m.mk g y‖))).exists
    have hlim := tendsto_setIntegral_of_monotone hs hmono hi.integrableOn
    rw [hun, setIntegral_univ] at hlim
    simpa only [pairing, he, integral_indicator (hs _)] using hlim

private theorem inner_integrable {r p : ℝ} (hc : r.HolderConjugate p)
    (hv : MemLp v (ENNReal.ofReal r) (dx Ω)) (hg : MemLp g (ENNReal.ofReal p) (dx Ω)) :
    Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω) := by
  let := hc.ennrealOfReal
  exact memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hv hg)

/-- Pass the weak identity to the target dual space, then recover the
target norm. The only time majorant needed is a scalar one. -/
private theorem tested_gain {q : ℝ≥0∞} {r p : ℝ} {B : ℝ → ℝ≥0∞}
    (hc : r.HolderConjugate p) (hd : Drift d) (he : Window.Tested Ω q t v w d G)
    (hv : AEStronglyMeasurable v (dx Ω)) (hw : MemLp w (ENNReal.ofReal r) (dx Ω))
    (hG : ∀ u ∈ Ioo 0 t, eLpNorm (G u) (ENNReal.ofReal r) (dx Ω) ≤ B u)
    (hm : Measurable B) (hb : (∫⁻ u in Ioo 0 t, B u) < ⊤) :
    Window.Tested Ω (ENNReal.ofReal p) t v w d G ∧
      eLpNorm v (ENNReal.ofReal r) (dx Ω) ≤
        eLpNorm w (ENNReal.ofReal r) (dx Ω) + ∫⁻ u in Ioo 0 t, B u := by
  let ν := volume.restrict (Ioo 0 t)
  let F (x : Field) (u : ℝ) := d u * pairing Ω (G u) x
  have hgood : ∀ᵐ u ∂ν, B u < ⊤ ∧ MemLp (G u) (ENNReal.ofReal r) (dx Ω) ∧
      ∀ (x : Field) (N : ℝ≥0∞), eLpNorm x (ENNReal.ofReal p) (dx Ω) ≤ N →
        N < ⊤ → ‖F x u‖ₑ ≤ B u * N := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_lt_top' hm.aemeasurable hb.ne]
      with u hu hbu
    have hu' := (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hc.pos).ne').mpr
      ((hG u hu).trans_lt hbu)
    refine ⟨hbu, hu', ?_⟩
    intro x N hx hn
    have hd' : ‖d u‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (hd.2 u)
    unfold F
    rw [eNorm_mul]
    exact (mul_le_of_le_one_left (by positivity) hd').trans
      ((pairing_le hc hu' (hx.trans_lt hn)).trans (mul_le_mul' (hG u hu) hx))
  have test : Window.Tested Ω (ENNReal.ofReal p) t v w d G := by
    intro g hg hi
    obtain ⟨z, hz, hzle, hlim⟩ := cut_tests hg q
    obtain ⟨hiv, hvlim⟩ := hlim v hi
    have hcut (n : ℕ) := he _ (hz n) (hiv n)
    have hmeas (n : ℕ) : AEStronglyMeasurable (F (z n)) ν := (hcut n).1.1
    have hconv : ∀ᵐ u ∂ν, Tendsto (fun n => F (z n) u) atTop (𝓝 (F g u)) := by
      filter_upwards [hgood] with u hu
      exact tendsto_const_nhds.mul (hlim _ (inner_integrable hc hu.2.1 hg)).2
    let N := eLpNorm g (ENNReal.ofReal p) (dx Ω)
    have hn : N < ⊤ := hg.eLpNorm_lt_top
    have hbi : Integrable (fun u => (B u * N).toReal) ν := by
      apply integrable_toReal_of_lintegral_ne_top (f := fun u => B u * N)
        (hm.mul measurable_const).aemeasurable
      rw [lintegral_mul_const' _ _ hn.ne]
      exact (ENNReal.mul_lt_top hb hn).ne
    have hdom (n : ℕ) : ∀ᵐ u ∂ν, ‖F (z n) u‖ ≤ (B u * N).toReal := by
      filter_upwards [hgood] with u hu
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono (ENNReal.mul_lt_top hu.1 hn).ne (hu.2.2 _ N (hzle n) hn)
    refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hconv,
      hasFiniteIntegral_of_dominated_convergence hbi.2 hdom hconv⟩, ?_⟩
    have htime := tendsto_integral_of_dominated_convergence _ hmeas hbi hdom hconv
    have hwlim := (hlim _ (inner_integrable hc hw hg)).2
    exact tendsto_nhds_unique hvlim ((hwlim.add htime).congr fun n => (hcut n).2.symm)
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  refine ⟨test, norm_le_of_test hc hv ?_⟩
  intro g hg hi
  rw [← pairing, (test g hg hi).2, add_mul, ← lintegral_mul_const' _ _ hg.eLpNorm_ne_top]
  refine (eNorm_add_le _ _).trans (add_le_add (pairing_le hc hw hg.eLpNorm_lt_top) ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hgood] with u hu
  exact hu.2.2 g _ le_rfl hg.eLpNorm_lt_top

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := exponent_fact one_lt_two

variable (D : Inputs K T P a 2)

/- Both the free field and the integrand use the same finite-window
Stokes bound. The projection contributes its L² norm only in the latter.
The time convolution has powers 3/4 and 1/2. -/
private theorem majorant (hs : Stokes24 K T a k) (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) 2 f → ∀ {Y}, D.Solves d f Y →
      ∀ t ∈ Ioc 0 k, let Ω := exterior K a
      ∃ B : ℝ → ℝ≥0∞, Measurable B ∧
        (∀ u ∈ Ioo 0 t, eLpNorm (Dx 0 (T.forward a 0 (t-u) 0 (P a (Y u)))) 4 (dx Ω) ≤ B u) ∧
        eLpNorm (Dx 0 (T.forward a 0 t 0 f)) 4 (dx Ω) + (∫⁻ u in Ioo 0 t, B u) ≤
          ENNReal.ofReal (L * t ^ (-(3/4:ℝ))) * eLpNorm f 2 (dx Ω) := by
  obtain ⟨C, hC, hS⟩ := hs
  have htwo (x : Field) : eLpNorm x 2 (dx (exterior K a)) =
      eLpNorm x (ENNReal.ofReal 2) (dx (exterior K a)) := by rw [ENNReal.ofReal_ofNat]
  simp_rw [htwo] at hS
  obtain ⟨H, hH, hP⟩ := D.helmholtz 2 D.lower
  obtain ⟨M, hM, hsol⟩ := Inputs.solution_bound D.stokes D.helmholtz D.lower D.upper hk
  let A := C + C * H
  have hA : 0 < A := by unfold A; positivity
  have h₁ : C ≤ A := le_add_of_nonneg_right (by positivity)
  have h₂ : C * H ≤ A := le_add_of_nonneg_left hC.le
  obtain ⟨L, hL, hgain⟩ := duhamel_gain (e := 3/4) hk hA hM (by norm_num) (by norm_num)
  refine ⟨L, hL, ?_⟩
  intro d hd f hf Y hY t ht Ω
  let B (u : ℝ) := ENNReal.ofReal A * (ENNReal.ofReal ((t-u) ^ (-(3/4:ℝ))) * ‖Y u‖ₑ)
  refine ⟨B, ?_, ?_, ?_⟩
  · have hm := hY.meas.eNorm
    unfold B
    fun_prop
  · intro u hu
    have hlag : t-u ∈ Ioc 0 k :=
      ⟨sub_pos.mpr hu.2, (sub_le_self t hu.1.le).trans ht.2⟩
    obtain ⟨hm, hσ, hbound⟩ := hP a D.scale _ (Lp.memLp (Y u))
    refine (hS _ hlag _ ⟨hm, hσ⟩).trans ((mul_le_mul_right hbound _).trans ?_)
    unfold B
    rw [Lp.eNorm_def, ENNReal.ofReal_mul hC.le, ← mul_assoc,
      mul_right_comm (ENNReal.ofReal C), ← ENNReal.ofReal_mul hC.le, mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _
  · have h := hgain _ hf.1.eLpNorm_lt_top (fun u => ‖Y u‖ₑ) (hsol D hd hf hY) t ht
    rw [htwo]
    refine le_trans ?_ h
    unfold B
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add ((hS t ht f hf).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁
        (Real.rpow_pos_of_pos ht.1 _).le)) _)) le_rfl

/-- At every positive time in the window, the L² solution itself has the
L⁴ bound and satisfies the weak reconstruction identity for L^(4/3)
tests. The constant is independent of the drift and the initial datum. -/
theorem gain (hs : Stokes24 K T a k) (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) 2 f → ∀ {Y}, D.Solves d f Y →
      ∀ t ∈ Ioc 0 k, let Ω := exterior K a
      Window.Tested Ω (4/3) t (Y t) (Dx 0 (T.forward a 0 t 0 f)) d
        (fun u => Dx 0 (T.forward a 0 (t-u) 0 (P a (Y u)))) ∧
      MemLp (Y t) 4 (dx Ω) ∧
      eLpNorm (Y t) 4 (dx Ω) ≤ ENNReal.ofReal (L * t ^ (-(3/4:ℝ))) * eLpNorm f 2 (dx Ω) := by
  obtain ⟨L, hL, h⟩ := majorant D hs hk
  refine ⟨L, hL, ?_⟩
  intro d hd f hf Y hY t ht Ω
  obtain ⟨B, hm, hG, hb⟩ := h hd hf hY t ht
  have hf₂ := hf.1.eLpNorm_lt_top
  rw [ENNReal.ofReal_ofNat] at hf₂
  have hfin := hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₂)
  have he := D.tested_q hd hf hY true 0 ht.1
  rw [← D.first_eq hY ht.1] at he
  have hc : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
  have htest := tested_gain (B := B) hc hd he (Lp.memLp _).aestronglyMeasurable
  simp only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3), ENNReal.ofReal_ofNat] at htest
  have mem {x : Field} := (memLp_iff_eLpNorm_of_ne_zero (f := x) (μ := dx Ω)
    (show (4:ℝ≥0∞) ≠ 0 by norm_num)).mpr
  obtain ⟨htest, hnorm⟩ := htest (mem ((le_add_right le_rfl).trans_lt hfin)) hG hm
    ((le_add_left le_rfl).trans_lt hfin)
  exact ⟨htest, mem (hnorm.trans_lt hfin), hnorm.trans hb⟩

/-- The Neumann series, with the size of the datum absorbed in a single
positive constant. Membership and the bound hold pointwise in time. -/
theorem solution_bound (hs : Stokes24 K T a k) (hk : 0 < k) (hd : Drift d)
    (hf : Good (exterior K a) 2 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 k,
      MemLp (D.solution d f t) 4 (dx (exterior K a)) ∧
      eLpNorm (D.solution d f t) 4 (dx (exterior K a)) ≤ ENNReal.ofReal (C * t ^ (-(3/4:ℝ))) := by
  obtain ⟨L, hL, h⟩ := gain D hs hk
  let N := eLpNorm f 2 (dx (exterior K a))
  have hN : N < ⊤ := by simpa only [ENNReal.ofReal_ofNat] using hf.1.eLpNorm_lt_top
  refine ⟨L * (N.toReal + 1), by positivity, ?_⟩
  intro t ht
  obtain ⟨_, hm, hb⟩ := h hd hf (D.solution_spec hd hf).1 t ht
  refine ⟨hm, hb.trans ?_⟩
  rw [mul_right_comm L (N.toReal + 1), ENNReal.ofReal_mul (mul_nonneg hL.le
    (Real.rpow_pos_of_pos ht.1 _).le)]
  exact mul_le_mul_right ((ENNReal.ofReal_toReal hN.ne).symm.le.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))) _

/-- Every L^(4/3) field is now a valid test for the Neumann series,
including integrability of the scalar time integral. -/
theorem solution_pairing (hs : Stokes24 K T a k) (hd : Drift d)
    (hf : Good (exterior K a) 2 f) (ht : t ∈ Ioc 0 k)
    (hg : MemLp g (4/3) (dx (exterior K a))) :
    let Ω := exterior K a
    let Y := D.solution d f
    let F := fun u => d u * pairing Ω (Dx 0 (T.forward a 0 (t-u) 0 (P a (Y u)))) g
    IntegrableOn F (Ioo 0 t) ∧
      pairing Ω (Y t) g = pairing Ω (Dx 0 (T.forward a 0 t 0 f)) g + ∫ u in Ioo 0 t, F u := by
  obtain ⟨_, _, h⟩ := gain D hs (ht.1.trans_le ht.2)
  obtain ⟨he, hm, _⟩ := h hd hf (D.solution_spec hd hf).1 t ht
  apply he g hg
  have hc : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
  have hi := inner_integrable (Ω := exterior K a) (v := ⇑(D.solution d f t)) (g := g) hc
  simp only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3), ENNReal.ofReal_ofNat] at hi
  exact hi hm hg

/-- The projected input for a subsequent fixed-domain smoothing estimate
is solenoidal and obeys the same power bound. -/
theorem projected_solution_bound (hs : Stokes24 K T a k) (hk : 0 < k) (hd : Drift d)
    (hf : Good (exterior K a) 2 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 k,
      Good (exterior K a) 4 (P a (D.solution d f t)) ∧
      eLpNorm (P a (D.solution d f t)) 4 (dx (exterior K a)) ≤
        ENNReal.ofReal (C * t ^ (-(3/4:ℝ))) := by
  obtain ⟨C, hC, h⟩ := solution_bound D hs hk hd hf
  obtain ⟨H, hH, hP⟩ := D.helmholtz 4 (by norm_num)
  simp only [ENNReal.ofReal_ofNat] at hP
  refine ⟨H * C, mul_pos hH hC, ?_⟩
  intro t ht
  obtain ⟨hm, hb⟩ := h t ht
  obtain ⟨hm', hσ, hb'⟩ := hP a D.scale _ hm
  refine ⟨⟨by simpa only [ENNReal.ofReal_ofNat] using hm', hσ⟩, hb'.trans ?_⟩
  rw [mul_assoc, ENNReal.ofReal_mul hH.le]
  exact mul_le_mul_right hb _

end Finn.InteriorFour
