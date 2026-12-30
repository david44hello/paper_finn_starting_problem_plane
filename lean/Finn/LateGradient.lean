-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestartNormDual
public import Finn.VolterraSpatial
public import Finn.DualMildSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.LateGradient

open scoped ContDiff

/-! Uniform convergence of fields and a uniform L² bound for the weak
gradient imply finite Dirichlet integral for a smooth interior limit.
No regularity estimate on the boundary or on the pressure enters. -/

variable {Ω : Set Plane} {v U E : Field} {C : ℝ≥0∞}

private theorem local_bound (ho : IsOpen Ω) (hv : ContinuousOn v Ω)
    (ht : ∀ g : Field, SmoothTest Ω g → ‖pairing Ω v g‖ₑ ≤ C * eLpNorm g 2 (dx Ω))
    {S : Set Plane} (hs : IsCompact S) (hs' : S ⊆ Ω) :
    ∃ w : Field, MemLp w 2 (dx Ω) ∧ EqOn w v S ∧ eLpNorm w 2 (dx Ω) ≤ C := by
  obtain ⟨L,hL,hSL,hLΩ⟩ := exists_compact_between hs ho hs'
  obtain ⟨χ,hχ,hχ01,hχs,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hs.isClosed hSL
  have hχL : tsupport χ ⊆ L := by
    rw [tsupport,hχs]
    exact closure_minimal interior_subset hL.isClosed
  let w := χ • v
  have hw : tsupport w ⊆ L := (tsupport_smul_subset_left χ v).trans hχL
  have hcont : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ Ω
    · exact hχ.continuous.continuousAt.smul (hv.continuousAt (ho.mem_nhds hy))
    have he : w =ᶠ[𝓝 y] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hx => hy (hLΩ (hw hx))
    exact continuousAt_const.congr he.symm
  have hm : MemLp w 2 (dx Ω) :=
    (hcont.memLp_of_hasCompactSupport (μ := volume) (hL.of_isClosed_subset (isClosed_tsupport _) hw)).restrict _
  refine ⟨w,hm,fun y hy => ?_,RestartNorm.norm_le_of_smooth (p := 2) ho hm le_rfl ?_⟩
  · simp [w,(hχ1 y).mp hy]
  intro g hg
  have hg' : SmoothTest Ω (χ • g) := ⟨hχ.smul hg.1,hg.2.1.smul_left,
    (tsupport_smul_subset_left χ g).trans (hχL.trans hLΩ)⟩
  have he : pairing Ω w g = pairing Ω v (χ • g) := by
    simp only [pairing,w,Pi.smul_apply',real_inner_smul_left,real_inner_smul_right]
  rw [he]
  refine (ht _ hg').trans (mul_le_mul_right ?_ _)
  apply eLpNorm_mono (DualMild.smooth_mem hg').aestronglyMeasurable
  intro y
  have hy := hχ01 (mem_range_self y)
  rw [Pi.smul_apply',norm_smul,Real.norm_of_nonneg hy.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hy.2

private theorem global_mem (ho : IsOpen Ω) (hv : ContinuousOn v Ω) (hC : C < ⊤)
    (ht : ∀ g : Field, SmoothTest Ω g → ‖pairing Ω v g‖ₑ ≤ C * eLpNorm g 2 (dx Ω)) :
    MemLp v 2 (dx Ω) := by
  have : LocallyCompactSpace Ω := ho.locallyCompactSpace
  let L (n : ℕ) := Subtype.val '' compactCovering Ω n
  have hc (n) : IsCompact (L n) :=
    (isCompact_compactCovering Ω n).image continuous_subtypeVal
  have hs (n) : L n ⊆ Ω := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  choose w hm he hb using fun n => local_bound ho hv ht (hc n) (hs n)
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  refine (Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := w) (Eventually.of_forall hb)
      (fun n => (hm n).aestronglyMeasurable) (hv.aestronglyMeasurable ho.measurableSet) ?_).trans_lt hC
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  obtain ⟨j,hj⟩ := exists_mem_compactCovering (⟨y,hy⟩ : Ω)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (he n (show y ∈ L n from ⟨⟨y,hy⟩, compactCovering_subset Ω hn hj,rfl⟩)).symm

private theorem pairing_limit {f : ℕ → Field} {g : Field}
    (hf : ∀ n, MemLp (f n) 2 (dx Ω)) (hg : SmoothTest Ω g)
    (hv : ContinuousOn v Ω)
    (hl : Tendsto (fun n => eLpNorm (f n - v) ⊤ (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => pairing Ω (f n) g) atTop (𝓝 (pairing Ω v g)) := by
  have : IsLocallyFiniteMeasure (dx Ω) := by unfold dx; infer_instance
  have hi : Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp
    · exact ((hv.mono hg.2.2).inner hg.1.continuous.continuousOn).integrableOn_compact hg.2.1
    exact fun y hy => subset_tsupport g (show g y ≠ 0 from fun h => hy (by simp [h]))
  have h₁ : MemLp g 1 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  have h := ENNReal.Tendsto.mul_const hl (Or.inr h₁.eLpNorm_ne_top)
  rw [zero_mul] at h
  rw [tendsto_iff_eNorm_sub_tendsto_zero]
  refine tendsto_const_nhds.squeeze h (fun _ => zero_le) fun n => ?_
  have he : pairing Ω (f n) g - pairing Ω v g = pairing Ω (f n - v) g := by
    simp only [pairing,Pi.sub_apply,inner_sub_left]
    rw [integral_sub (EnergyTest.inner_integrable (hf n) (DualMild.smooth_mem hg)) hi]
  rw [he]
  exact Window.pairing_top_le h₁

theorem finite (ho : IsOpen Ω) (hE : Lift E) (hU : ContDiffOn ℝ ∞ U Ω)
    {f : ℕ → Field} {D : ℕ → Force}
    (hz : ∀ n, ZeroTrace Ω (f n + E) (D n)) (hC : C < ⊤)
    (hb : ∀ n (i : Fin 2), eLpNorm (fun y => D n y i) 2 (dx Ω) ≤ C)
    (hl : Tendsto (fun n => eLpNorm (f n - U) ⊤ (dx Ω)) atTop (𝓝 0)) :
    MemLp (grad U) 2 (dx Ω) := by
  let w := U+E
  have hw : ContDiffOn ℝ 1 w Ω := (hU.add hE.1.contDiffOn).of_le (by simp)
  have ht : Tendsto (fun n => eLpNorm (f n + E - w) ⊤ (dx Ω)) atTop (𝓝 0) := by
    simpa only [w, add_sub_add_right_eq_sub] using hl
  refine memLp_pi_iff.mpr fun i => ?_
  have hd : MemLp (Dx i w) 2 (dx Ω) := by
    apply global_mem ho (VolterraBridge.dx_cont ho hw i) hC
    intro g hg
    rw [VolterraBridge.parts ho hw hg i, eNorm_neg]
    have hlim := pairing_limit (fun n => (hz n).1) (Tested.smooth_Dx hg i) hw.continuousOn ht
    apply le_of_tendsto' hlim.eNorm
    intro n
    rw [← eNorm_neg, ← DualMild.parts (hz n) hg i]
    exact (RestartNorm.pairing_le (q := 2) (p := 2) Ω _ g).trans (mul_le_mul_left (hb n i) _)
  have he : MemLp (Dx i E) 2 (dx Ω) :=
    DualMild.smooth_mem (Ω := univ) (Tested.smooth_Dx ⟨hE.1,hE.2.1,subset_univ _⟩ i)
      |>.mono_measure (by simp [dx,Measure.restrict_le_self])
  refine (hd.sub he).ae_eq ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  change Dx i (U+E) y - Dx i E y = Dx i U y
  unfold Dx
  rw [fderiv_add ((hU.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
    (hE.1.differentiable (by simp) y)]
  exact add_sub_cancel_right (fderiv ℝ U y (axis i)) (fderiv ℝ E y (axis i))

end Finn.LateGradient
