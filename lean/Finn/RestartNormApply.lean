-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestartNormProof
public import Finn.RestartNormLinear
public import Finn.EnergyUniqueDifference
public import Finn.TestedDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestartNorm

/-! Apply the linear energy-class formula to the actual difference of
weak solutions. The splitting of the propagated stress is proved by
L² duality at positive lags, before taking the scalar time integral. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a s t : ℝ} {h : Speed} {u v w : Flow} {E f g : Field}

/-- L⁴ slices for almost every time, without a pointwise regularity input. -/
private theorem slices (hΩ : MeasurableSet Ω) (hE : Lift E) (hh : Start h)
    (hu : WeakSolution Ω E h f u) (hs : 0 ≤ s) (hst : s < t) :
    ∀ᵐ r ∂volume.restrict (Ioo s t), MemLp (u r) 4 (dx Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h4 := EnergyUnique.solution_memLp_four hΩ hE hh hu (hs.trans_lt hst)
  have hi := h4.integrable_norm_rpow (by norm_num) (by finiteness)
  refine ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hs) le_rfl) ?_
  filter_upwards [h4.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with r hm hr
  exact (integrable_norm_rpow_iff hm (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by finiteness)).mp hr

private theorem tensor_two {x y : Field} (hx : MemLp x 4 (dx Ω)) (hy : MemLp y 4 (dx Ω)) :
    MemLp (tensor x y) 2 (dx Ω) := by
  have := EnergyUnique.four_four
  exact memLp_pi_iff.mpr fun i => (hy.eval_piLp i).smul (r := 2) hx

private theorem stress_integrable {F : Force} {z : Field} (hF : MemLp F 2 (dx Ω))
    (hz : tensorNorm Ω (grad z) 2 < ⊤) :
    Integrable (fun y => pair (F y) (grad z y)) (dx Ω) := by
  have hG : MemLp (fun y => matrixSize (grad z y)) 2 (dx Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr hz
  refine ((Window.matrix_memLp hF).integrable_mul hG).mono' ?_
    (ae_of_all _ fun _ => Window.pair_le _ _)
  unfold pair
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  have hd : Measurable (Dx i z) := measurable_fderiv_apply_const ℝ z (axis i)
  exact (hF.eval i).aestronglyMeasurable.inner hd.aestronglyMeasurable

private theorem projected_zero (hw : Window K T) (hp : Window.Helmholtz K P)
    (hl : Tested.ProjectionLaws K T P) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) :
    T.projected a h t s 0 =ᵐ[dx (exterior K a)] 0 := by
  refine ((hl a ha h hh s t hst).2 0 MemLp.zero).trans ?_
  obtain ⟨_,_,hP⟩ := hp 2 (by norm_num)
  obtain ⟨hm,hd,hn⟩ := hP a ha 0 MemLp.zero
  obtain ⟨_,_,H⟩ := hw (t-s) (sub_pos.mpr hst) 2 (by norm_num) _ le_rfl
  have he := ((H a ha h hh s t ⟨sub_pos.mpr hst,le_rfl⟩).1 _ hm hd).1
  apply (eLpNorm_eq_zero_iff (by norm_num : ENNReal.ofReal 2 ≠ 0)).mp
  exact nonpos_iff_eq_zero.mp (he.trans ((mul_le_mul_right hn _).trans (by simp)))

/-- Testing with the projected adjoint proves the sign and additivity
on the L² stresses, also for the original time-dependent drift. -/
private theorem split_pairing (hw : Window K T) (hg : Window.LowGradient K T)
    (hp : Window.Helmholtz K P) (hd : Window.Duality K T P)
    (hl : Tested.ProjectionLaws K T P) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (htest : SmoothTest (exterior K a) g)
    {F G : Force} (hF : MemLp F 2 (dx (exterior K a))) (hG : MemLp G 2 (dx (exterior K a))) :
    pairing (exterior K a) (T.divergence a h t s (-(F+G)) + T.projected a h t s 0) g =
      -pairing (exterior K a) (T.divergence a h t s F + T.divergence a h t s G) g := by
  let Ω := exterior K a
  let z := T.adjoint a h t s (P a g)
  have hgm : MemLp g 2 (dx Ω) :=
    (htest.1.continuous.memLp_of_hasCompactSupport (μ := volume) htest.2.1).restrict _
  obtain ⟨_,_,hP⟩ := hp 2 (by norm_num)
  obtain ⟨_,_,hb⟩ := hg (t-s) (sub_pos.mpr hst) 2 (by norm_num) 2 le_rfl le_rfl
  rw [ENNReal.ofReal_ofNat] at hP hb
  obtain ⟨hm,hs,_⟩ := hP a ha g hgm
  have hz : tensorNorm Ω (grad z) 2 < ⊤ :=
    (hb a ha h hh s t ⟨sub_pos.mpr hst,le_rfl⟩ _ hm hs).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.eLpNorm_lt_top)
  have hi {J : Force} (hJ : MemLp J 2 (dx Ω)) :=
    Tested.integrable_inner (Tested.divergence_mem hw ha hh hst hJ) hgm
  have hdual := (hd a ha h hh s t hst 2 le_rfl 2 le_rfl g (by
    norm_num [Real.conjExponent]; exact hgm)).2
  rw [ENNReal.ofReal_ofNat] at hdual
  have he (J : Force) : pairing Ω (T.divergence a h t s J + T.projected a h t s 0) g =
      pairing Ω (T.divergence a h t s J) g := by
    apply integral_congr_ae
    filter_upwards [projected_zero hw hp hl ha hh hst] with y hy
    simp [hy]
  have hsum := (hF.add hG).neg
  rw [he, Tested.pairing_add (hi hF) (hi hG), hdual _ hsum (hi hsum),
    hdual _ hF (hi hF), hdual _ hG (hi hG)]
  have hpair (A B C : Tensor) : pair (-(A+B)) C = -(pair A C + pair B C) := by
    simp only [pair, Pi.neg_apply, Pi.add_apply, inner_neg_left, inner_add_left,
      Finset.sum_neg_distrib, Finset.sum_add_distrib]
  simp only [Pi.neg_apply, Pi.add_apply, hpair]
  rw [integral_neg, integral_add (stress_integrable hF hz) (stress_integrable hG hz)]
  abel

/-- Apply the ordinary linear formula to the zero-trace difference.
No regularity at late times or smallness of the data is required here. -/
theorem mild_of_linear (hK : Body K) (hw : Window K T) (hg : Window.LowGradient K T)
    (hp : Window.Helmholtz K P) (hd : Window.Duality K T P)
    (hl : Tested.ProjectionLaws K T P) (hm : LinearMild K T)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hE : Lift E) (hh : Start h)
    (hv : WeakSolution (exterior K a) E h 0 v) (hf : Datum (exterior K a) f)
    (hu : WeakSolution (exterior K a) E h f u) : Mild K T a h v (u-v) := by
  let Ω := exterior K a
  let w := u - v
  have hΩ := Tested.measurable_exterior hK a
  have hspeed : MeasurableSpeed h := ⟨hh.1.measurable, ShiftDrift.start_range hh⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  intro t hst g htest
  have hlt := sub_pos.mp hst.1
  have H := EnergyUnique.two_data_valid hΩ ha hE hh hu hv hf (hs.trans_lt hlt)
  rw [EnergyUnique.forcing_eq_nonlinearStress] at H
  obtain ⟨_,_,_,_,hF,⟨hmeas,hbdd,G,hgrad,htrace⟩,_,hsol,hweak,heq⟩ := H
  have hadm : EnergyTest.Admissible Ω t w G := ⟨hmeas,hbdd,hgrad,htrace,hsol,hweak⟩
  have hdens := EnergyTest.forced_of_momentum heq
  have hlin := hm a ha h hspeed s t hs hlt w 0 (nonlinearStress v w) G hadm
    (show MemLp (Function.uncurry (0 : Flow)) 2 (EnergyTest.cylinder Ω t) from MemLp.zero)
    hF (fun φ hφ => hdens φ ⟨hφ.1,hφ.2.1,
      hφ.2.2.1.trans (prod_mono_left (Ioo_subset_Ioo_left hs)),hφ.2.2.2⟩) g htest
  let j := fun r => pairing Ω (T.divergence a h t r (crossStress (v r) (w r)) +
    T.divergence a h t r (tensor (w r) (w r))) g
  let k := fun r => pairing Ω (T.divergence a h t r (nonlinearStress v w r) +
    T.projected a h t r 0) g
  have he : k =ᵐ[volume.restrict (Ioo s t)] -j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, slices hΩ hE hh hu hs hlt,
      slices hΩ hE hh hv hs hlt] with r hr hur hvr
    have hwr : MemLp (w r) 4 (dx Ω) := hur.sub hvr
    have hsign : nonlinearStress v w r = -(crossStress (v r) (w r) + tensor (w r) (w r)) := by
      unfold nonlinearStress crossStress
      abel
    unfold k j
    rw [hsign]
    exact split_pairing hw hg hp hd hl ha hspeed hr.2 htest
      ((tensor_two hvr hwr).add (tensor_two hwr hvr)) (tensor_two hwr hwr)
  have hk : IntegrableOn k (Ioo s t) := hlin.1
  have hij : IntegrableOn (-j) (Ioo s t) := hk.congr he
  have hint : (∫ r in Ioo s t, k r) = -(∫ r in Ioo s t, j r) :=
    (integral_congr_ae he).trans (integral_neg _)
  exact ⟨show IntegrableOn j (Ioo s t) by simpa using hij.neg,
    hlin.2.trans ((congrArg (_ + ·) hint).trans (sub_eq_add_neg _ _).symm)⟩

end Finn.RestartNorm

