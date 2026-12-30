-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyUniqueLady
public import Finn.Reduction
public import Finn.Lift
public import Finn.Rigidity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.EnergyUnique

/-! Subtract two solutions in the actual weak formulation. The lift cancels
even for a merely continuous speed profile. -/

variable {Ω K : Set Plane} {E u₀ : Field} {h : ℝ → ℝ} {v u : Flow} {T a : ℝ}

private theorem errors_sub {V : Type} [NormedAddCommGroup V] {f g : ℕ → Plane → V}
    {x y : Plane → V}
    (hf : Tendsto (fun n => eLpNorm (f n - x) 2 (dx Ω)) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (g n - y) 2 (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - g n - (x - y)) 2 (dx Ω)) atTop (𝓝 0) := by
  have ht := hf.add hg
  rw [zero_add] at ht
  refine tendsto_const_nhds.squeeze ht (fun _ => bot_le) fun n => ?_
  rw [sub_sub_sub_comm]
  exact eLpNorm_sub_le (by norm_num)

theorem zeroTrace_sub {x y : Field} {G H : Force}
    (hx : ZeroTrace Ω x G) (hy : ZeroTrace Ω y H) : ZeroTrace Ω (x - y) (G - H) := by
  obtain ⟨hx, hG, f, hf, hxf, hGf⟩ := hx
  obtain ⟨hy, hH, g, hg, hyg, hHg⟩ := hy
  refine ⟨hx.sub hy, hG.sub hH, fun n => f n - g n, fun n =>
    ⟨(hf n).1.sub (hg n).1, (hf n).2.1.sub (hg n).2.1,
      (tsupport_sub _ _).trans (union_subset (hf n).2.2 (hg n).2.2)⟩,
    errors_sub hxf hyg, ?_⟩
  have he (n : ℕ) : grad (f n - g n) = grad (f n) - grad (g n) := by
    funext x i
    rw [grad, Dx, fderiv_sub ((hf n).1.differentiable (by simp) x)
      ((hg n).1.differentiable (by simp) x)]
    rfl
  simp_rw [he]
  exact errors_sub (f := fun n => grad (f n)) (g := fun n => grad (g n)) hGf hHg

theorem energy_sub (hv : EnergyClass Ω v T) (hu : EnergyClass Ω u T) :
    EnergyClass Ω (v - u) T := by
  obtain ⟨hv, hv', G, hG, hg⟩ := hv
  obtain ⟨hu, hu', H, hH, hh⟩ := hu
  refine ⟨hv.sub hu, lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hv', hu'⟩),
    G - H, hG.sub hH, ?_⟩
  · exact iSup₂_le fun t ht => (eLpNorm_sub_le (by norm_num)).trans
      (add_le_add (le_biSup (fun t => eLpNorm (v t) 2 (dx Ω)) ht)
        (le_biSup (fun t => eLpNorm (u t) 2 (dx Ω)) ht))
  · filter_upwards [hg, hh] with t ht ht'
    exact zeroTrace_sub ht ht'

private theorem integrable_pair {x y : Field} (hx : MemLp x 2 (dx Ω))
    (hy : MemLp y 2 (dx Ω)) : Integrable (fun p => inner ℝ (x p) (y p)) (dx Ω) := by
  refine (hx.norm.integrable_mul hy.norm).mono'
    (hx.aestronglyMeasurable.inner hy.aestronglyMeasurable) ?_
  exact ae_of_all _ fun p => norm_inner_le_norm _ _

theorem continuous_sub (hv : WeakContinuous Ω v) (hu : WeakContinuous Ω u) :
    WeakContinuous Ω (v - u) := by
  refine ⟨fun t ht => (hv.1 t ht).sub (hu.1 t ht), fun y hy => ?_⟩
  refine ((hv.2 y hy).sub (hu.2 y hy)).congr fun t ht => ?_
  simp only [Pi.sub_apply, inner_sub_left]
  rw [integral_sub (integrable_pair (hv.1 t ht) hy) (integrable_pair (hu.1 t ht) hy)]

theorem momentum_sub {F G : Stress} (hv : Momentum Ω (Ioi 0) h v F)
    (hu : Momentum Ω (Ioi 0) h u G) : Momentum Ω (Ioo 0 T) h (v - u) (F - G) := by
  intro φ hφ
  have ht : Test Ω (Ioi 0) φ :=
    ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans (prod_mono_left Ioo_subset_Ioi_self), hφ.2.2.2⟩
  obtain ⟨iv, ev⟩ := hv φ ht
  obtain ⟨iu, eu⟩ := hu φ ht
  have he := integral_sub iv iu
  rw [ev, eu, sub_zero] at he
  have hsub := And.intro (iv.sub iu) he
  simp only [Pi.sub_apply, inner_sub_left, pair, Finset.sum_sub_distrib]
  simpa only [Pi.sub_def, pair, sub_sub_sub_comm] using hsub

/-- Recover L⁴ for the velocity before subtracting the lift. -/
theorem solution_memLp_four (hΩ : MeasurableSet Ω) (hE : Lift E) (hh : Start h)
    (hv : WeakSolution Ω E h u₀ v) (hT : 0 < T) :
    MemLp (Function.uncurry v) 4 (cylinder Ω 0 T) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hE4 : MemLp E 4 (dx Ω) :=
    (hE.1.continuous.memLp_of_hasCompactSupport (μ := volume) hE.2.1).restrict Ω
  have hlift : MemLp (fun p : ℝ × Plane => h p.1 • E p.2) 4 (cylinder Ω 0 T) := by
    apply (hE4.comp_snd (volume.restrict (Ioo (0 : ℝ) T))).of_le
      (((hh.1.comp continuous_fst).smul (hE.1.continuous.comp continuous_snd)).aestronglyMeasurable)
    refine ae_of_all _ fun p => ?_
    have hp := ShiftDrift.start_range hh p.1
    change ‖h p.1 • E p.2‖ ≤ ‖E p.2‖
    rw [norm_smul, Real.norm_of_nonneg hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  have hz := energy_memLp_four hΩ (hv.2.2.2.1 T hT)
  simpa only [Function.uncurry, Pi.sub_def, Pi.add_apply, Pi.smul_apply, add_sub_cancel_right]
    using! hz.sub hlift

theorem four_four : ENNReal.HolderTriple 4 4 2 := by
  apply ENNReal.HolderTriple.of_toReal
  constructor <;> norm_num

private theorem stress_memLp {μ : Measure (ℝ × Plane)}
    (hv : MemLp (Function.uncurry v) 4 μ) : MemLp (Function.uncurry (negativeProduct v v)) 2 μ := by
  have := four_four
  refine memLp_pi_iff.mpr fun i => ?_
  exact ((hv.eval_piLp i).smul (r := 2) hv).neg

abbrev forcing (v u : Flow) : Stress := negativeProduct v v - negativeProduct u u

/-- With w = v - u, this is exactly the three-term perturbation stress
required by `PerturbationBounds.valid`. -/
theorem forcing_eq_nonlinearStress (v u : Flow) :
    forcing v u = nonlinearStress u (v - u) := by
  funext t y i
  simp only [forcing, negativeProduct, nonlinearStress, tensor, Pi.sub_apply, Pi.neg_apply,
    PiLp.sub_apply, sub_smul, smul_sub]
  abel

private theorem sub_valid {g₀ w₀ : Field}
    (hΩ : MeasurableSet (exterior K a)) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hv : WeakSolution (exterior K a) E h u₀ v)
    (hu : WeakSolution (exterior K a) E h g₀ u)
    (hf : Datum (exterior K a) w₀) (hw : u₀ - g₀ = w₀) (hT : 0 < T) :
    (EnergyData.mk a h T w₀ (v - u) (forcing v u)).Valid K := by
  have hL : MemLp E 2 (dx (exterior K a)) :=
    (hE.1.continuous.memLp_of_hasCompactSupport (μ := volume) hE.2.1).restrict _
  refine ⟨ha, hh, hT, hf,
    (stress_memLp (solution_memLp_four hΩ hE hh hv hT)).sub
      (stress_memLp (solution_memLp_four hΩ hE hh hu hT)), ?_, ?_, ?_,
    fun y hy => ((continuous_sub hv.1 hu.1).2 y hy).mono Icc_subset_Ici_self,
    momentum_sub hv.2.2.2.2 hu.2.2.2.2⟩
  · have he := energy_sub (hv.2.2.2.1 T hT) (hu.2.2.2.1 T hT)
    have hc : (fun t => v t + h t • E) - (fun t => u t + h t • E) = v - u := by
      funext t
      simp
    rwa [hc] at he
  · filter_upwards [hv.2.1, hu.2.1] with y hy hy'
    change v 0 y - u 0 y = w₀ y
    rw [hy, hy', ← hw, Pi.sub_apply]
  · intro t ht
    have h₁ : Datum (exterior K a) (v t + h t • E) :=
      ⟨(hv.1.1 t ht.1).add (hL.const_smul _), hv.2.2.1 t ht.1⟩
    have h₂ : Datum (exterior K a) (u t + h t • E) :=
      ⟨(hu.1.1 t ht.1).add (hL.const_smul _), hu.2.2.1 t ht.1⟩
    simpa only [neg_one_smul, ← sub_eq_add_neg, add_sub_add_right_eq_sub]
      using! Lift.solenoidal_add_smul h₁ h₂ (-1)

/-- The perturbation of a solution started from rest has precisely the
other solution's initial field. Its signed forcing is the tensor difference. -/
theorem two_data_valid (hΩ : MeasurableSet (exterior K a)) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hv : WeakSolution (exterior K a) E h u₀ v)
    (hu : WeakSolution (exterior K a) E h 0 u) (hf : Datum (exterior K a) u₀) (hT : 0 < T) :
    (EnergyData.mk a h T u₀ (v - u) (forcing v u)).Valid K :=
  sub_valid hΩ ha hE hh hv hu hf (sub_zero _) hT

/-- Difference with the same initial data. In particular the L² assumption
on the stress in the linear energy equation is proved from the weak class. -/
theorem difference_valid (hΩ : MeasurableSet (exterior K a)) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hv : WeakSolution (exterior K a) E h u₀ v)
    (hu : WeakSolution (exterior K a) E h u₀ u) (hT : 0 < T) :
    (EnergyData.mk a h T 0 (v - u) (forcing v u)).Valid K :=
  sub_valid hΩ ha hE hh hv hu (Geometry.datum_zero _) (sub_self _) hT

end Finn.EnergyUnique
