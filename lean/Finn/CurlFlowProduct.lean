-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CurlFlowTrace
public import Finn.ExtensionHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.CurlFlow
open Vorticity FarSource

/-! With joint data we can also test on the product space. We check
absolute integrability separately for the velocity, stress and both
orders of the annular terms before using the iterated equation. -/

variable {I J : Set ℝ} {K Ω : Set Plane} {h : Speed} {w : Flow} {c : Coefficients}
  {f : Probe} {p r M : ℝ≥0∞} {ζ ρ : Scalar} {F : Stress}

private theorem mem_U {μ : Measure ST} {u : ST → Vec} (hu : MemLp u p μ) (i : Fin 2) :
    MemLp (fun x => U (u x) i) p μ := by
  unfold U
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact (hu.eval_piLp 1).neg
  simp only [hi, ↓reduceIte]
  exact hu.eval_piLp 0

private theorem mul_factor {u : Probe} {μ : Measure ST} [IsLocallyFiniteMeasure μ]
    {g : Probe} (hu : MemLp u p μ) (hp : 1 ≤ p) (hg : CompactFactor g) :
    Integrable (fun x => u x * g x) μ :=
  (hu.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport hg.1 hg.2

/-- Product-space testing only needs estimates on a set J containing
the time support. In particular J may be a compact subset of I. -/
theorem product (he : equation I h w c) (hh : Continuous h)
    (hf : ScalarTest I f) (hj : ScalarTest J f) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hw : MemLp (Function.uncurry w) p ((volume.restrict J).prod volume))
    (hF : MemLp (Function.uncurry c.force) r ((volume.restrict J).prod volume))
    (h₁ : ∀ i, MemLp (Function.uncurry (c.first i)) r ((volume.restrict J).prod volume))
    (h₂ : ∀ i j, MemLp (Function.uncurry (c.second i j)) r ((volume.restrict J).prod volume)) :
    Vanishes (balance h w c f) := by
  let μ := (volume.restrict J).prod (volume : Measure Plane)
  have hv : Integrable (fun x : ST => curlTerm (w x.1 x.2) (adj h f x.1) x.2) μ :=
    integrable_finsetSum _ fun i _ => mul_factor (mem_U hw i) hp (Dx_adj_factor hh hf i)
  have hforce : Integrable (fun x : ST => forceTerm (c.force x.1 x.2) (slice f x.1) x.2) μ := by
    simp only [forceTerm, Dx_slice hf.1, Dx_slice (smooth_d hf.1 _)]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      mul_factor (mem_U (hF.eval j) i).neg hr ((hf.d i).d j).factor
  have ha : Integrable (fun x : ST => ∑ i, c.first i x.1 x.2 * Dx i (slice f x.1) x.2) μ := by
    simp only [Dx_slice hf.1]
    exact integrable_finsetSum _ fun i _ => mul_factor (h₁ i) hr (hf.d i).factor
  have hb : Integrable (fun x : ST => ∑ i, ∑ j,
      c.second i j x.1 x.2 * Dx i (Dx j (slice f x.1)) x.2) μ := by
    simp only [Dx_slice hf.1, Dx_slice (smooth_d hf.1 _)]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      mul_factor (h₂ i j) hr ((hf.d j).d i).factor
  have hi : Integrable (balance h w c f) ((volume.restrict J).prod volume) :=
    ((hv.add hforce).sub ha).add hb
  have hs : Function.support (balance h w c f) ⊆ J ×ˢ (univ : Set Plane) := by
    intro x hx
    refine ⟨?_, mem_univ _⟩
    by_contra ht
    exact hx (by simp [balance, hj.adj_off ht, (hj.off ht).1, Dx_zero_fn, curlTerm, forceTerm])
  rw [Measure.restrict_prod_eq_prod_univ] at hi
  have ht := (integrableOn_iff_integrable_of_support_subset hs).mp hi
  exact ⟨ht, (integral_prod _ ht).trans (he f hf).2.2⟩

/-- On finite time sets, an a.e. bound on the spatial norm gives
product-space membership. -/
theorem mem_of_uniform {X : Type} [NormedAddCommGroup X] {a : ℝ → Plane → X}
    {ν : Measure Plane} [SFinite ν] (hJ : volume J < ⊤)
    (hp : p ≠ 0) (hfin : p ≠ ⊤) (hM : M < ⊤)
    (ha : AEStronglyMeasurable (Function.uncurry a) ((volume.restrict J).prod ν))
    (hb : ∀ᵐ s ∂volume.restrict J, eLpNorm (a s) p ν ≤ M) :
    MemLp (Function.uncurry a) p ((volume.restrict J).prod ν) := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp hfin ha,
    lintegral_prod _ (ha.eNorm.pow_const p.toReal)]
  refine (lintegral_mono_ae (g := fun _ => M ^ p.toReal) ?_).trans_lt ?_
  · filter_upwards [ha.prodMk_left, hb] with s hs h
    change AEStronglyMeasurable (a s) ν at hs
    have hu := ENNReal.rpow_le_rpow h (show 0 ≤ p.toReal from ENNReal.toReal_nonneg)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hfin hs, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ (ENNReal.toReal_pos hp hfin).ne', ENNReal.rpow_one] at hu
    exact hu
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hM.ne) hJ

private theorem force_mem (hz : Mask ζ) (ho : outside ⊆ Ω) (hΩ : MeasurableSet Ω)
    (hm : Joint I (cutForce ζ F))
    (hf : MemLp (Function.uncurry F) p ((volume.restrict I).prod (dx Ω))) :
    MemLp (Function.uncurry (cutForce ζ F)) p ((volume.restrict I).prod volume) := by
  have he : ((volume.restrict I).prod (dx Ω)) =
      ((volume.restrict I).prod volume).restrict ((univ : Set ℝ) ×ˢ Ω) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  rw [he] at hf
  have ha := (memLp_indicator_iff_restrict
    (MeasurableSet.univ.prod hΩ).nullMeasurableSet).mpr hf
  refine ha.of_le hm (ae_of_all _ fun x => ?_)
  by_cases hx : x.2 ∈ Ω
  · simp only [Function.uncurry, cutForce, indicator_of_mem
      (show x ∈ (univ : Set ℝ) ×ˢ Ω from ⟨mem_univ _, hx⟩), norm_smul,
      Real.norm_of_nonneg (hz.range x.2).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hz.range _).2
  simp [Function.uncurry, cutForce, zero_off hz ho hx, hx]

variable {B : Flow} {ψ : ℝ → Scalar} {S C : ℝ≥0∞}

/-- The energy identity is absolutely integrable on the product space
when the fields satisfy the joint measurability clauses. -/
theorem energy_product {P : EnergyData} (hr : EnergyResult K P ζ ρ ψ B S C)
    (hK : Body K) (hp : P.Valid K) (hS : S < ⊤) (hC : C < ⊤)
    (hψ : ∀ s ∈ Icc 0 P.T, Potential 2 S (P.z s) (ψ s))
    (hj : JointResult (Ioo 0 P.T) (corrected ζ ρ P.z ψ)
      (coefficients ζ ρ P.h P.z P.f ψ B)) (hf : ScalarTest (Ioo 0 P.T) f) :
    Vanishes (balance P.h (corrected ζ ρ P.z ψ) (coefficients ζ ρ P.h P.z P.f ψ B) f) := by
  obtain ⟨_, h₂, h₁⟩ := hr.profiles.product hp hC hj
  refine product (equation_of_system hr.toSystem) hp.2.1.1 hf hf one_le_two one_le_two ?_
    (force_mem hr.mask (outside_exterior hK hp.1) (Tested.measurable_exterior hK _)
      hj.force hp.2.2.2.2.1) (fun i => (h₁ i).mem) (fun i j => (h₂ i j).mem)
  refine mem_of_uniform measure_Ioo_lt_top two_ne_zero (by norm_num)
    (energy_closed hr hK hp hS hψ).2 hj.velocity ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact le_biSup (fun t => eLpNorm (corrected ζ ρ P.z ψ t) 2 volume) (Ioo_subset_Icc_self hs)

theorem joint_mono {X : Type} [TopologicalSpace X] {a : ℝ → Plane → X}
    (h : J ⊆ I) (ha : Joint I a) : Joint J a :=
  ha.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ h) le_rfl)

/-- For the linear history only the compact projection of the test
support is used, so there is no integrability requirement at minus infinity. -/
theorem linear_product {T : Evolution} {E : Field} {P : Trajectory}
    (hr : LinearResult K T E P ζ ρ ψ B C) (hK : Body K) (hp : P.Solution K T E)
    (hC : C < ⊤) (ha : ∀ t, P.annulus t < ⊤)
    (hj : JointResult P.I (corrected ζ ρ P.v ψ) (coefficients ζ ρ P.h P.v P.F ψ B))
    (hf : ScalarTest P.I f) :
    Vanishes (balance P.h (corrected ζ ρ P.v ψ) (coefficients ζ ρ P.h P.v P.F ψ B) f) := by
  let J := Prod.fst '' tsupport f
  let t := sSup J
  have hc : IsCompact J := hf.2.1.image continuous_fst
  have hJ : J ⊆ P.I := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hf.2.2 hx).1
  have hle {s : ℝ} (hs : s ∈ J) : s ≤ t := le_csSup hc.bddAbove hs
  have ht : ScalarTest J f := ⟨hf.1, hf.2.1, fun x hx => ⟨⟨x,hx,rfl⟩, mem_univ _⟩⟩
  have hZ := hp.2.2.2.2.2.2.2.1
  refine product (equation_of_system hr.toSystem) (FreeLift.continuous_speed hp.2.2.1) hf ht
    (by norm_num : (1 : ℝ≥0∞) ≤ 4) (by norm_num : (1 : ℝ≥0∞) ≤ 3) ?_ ?_ ?_ ?_
  · refine mem_of_uniform hc.measure_lt_top (by norm_num) (by norm_num)
      (linear_uniform hr hC (ha t)) (joint_mono hJ hj.velocity) ?_
    filter_upwards [ae_restrict_mem hc.measurableSet] with s hs
    exact le_biSup (fun r => eLpNorm (corrected ζ ρ P.v ψ r) 4 volume)
      (show s ∈ P.I ∩ Iic t from ⟨hJ hs, hle hs⟩)
  · have : SFinite (dx (exterior K P.a)) := by unfold dx; infer_instance
    have hm := hp.2.2.2.2.1.mono_measure
      (Measure.prod_mono (Measure.restrict_mono_set _ hJ) le_rfl)
    refine force_mem hr.mask (outside_exterior hK hp.1) (Tested.measurable_exterior hK _)
      (joint_mono hJ hj.force) (mem_of_uniform hc.measure_lt_top (by norm_num) (by norm_num)
        (M := 4 * P.Z K) (by finiteness) hm ?_)
    filter_upwards [ae_restrict_mem hc.measurableSet, hm.prodMk_left] with s hs hsm
    exact (eLpNorm_mono_real hsm (fun y => Extension.norm_le_matrixSize (P.F s y))).trans
      ((Smoothing.tensorNorm_three _ _).trans (mul_le_mul_right (stress_le K (hJ hs)) _))
  · intro i
    refine mem_of_uniform hc.measure_lt_top (by norm_num) (by norm_num)
      (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨ha t,hZ⟩)) (joint_mono hJ (hj.first i)) ?_
    filter_upwards [ae_restrict_mem hc.measurableSet, ae_restrict_of_ae hr.stress] with s hs hb
    exact ((hb (hJ hs)).first i).le.trans (mul_le_mul_right (add_le_add
      (annulus_le P (hJ hs) (hle hs)) (tensor_le hK hp (hJ hs))) _)
  intro i j
  refine mem_of_uniform hc.measure_lt_top (by norm_num) (by norm_num)
    (ENNReal.mul_lt_top hC (ha t)) (joint_mono hJ (hj.second i j)) ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with s hs
  exact ((hr.velocity s (hJ hs)).second i j).le.trans
    (mul_le_mul_right (annulus_le P (hJ hs) (hle hs)) _)

end Finn.CurlFlow
