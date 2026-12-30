-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Cluster
public import Finn.ShiftDrift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.Lift

variable {K Ω : Set Plane} {a : ℝ} {E E' φ : Field}

/-- The two lifts agree on the open half disk, which contains the scaled body.
Thus even the closed support of their difference lies in the fluid. -/
theorem smoothTest_sub (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hE' : Lift E') (hE : Lift E) : SmoothTest (exterior K a) (E' - E) := by
  refine ⟨hE'.1.sub hE.1, hE'.2.1.sub hE.2.1, ?_⟩
  have hopen : IsOpen (disk (1/2)) := isOpen_lt (by unfold radius; fun_prop) continuous_const
  have hs : tsupport (E' - E) ⊆ (disk (1/2))ᶜ := by
    refine closure_minimal ?_ hopen.isClosed_compl
    intro y hy hmem
    exact hy (by rw [Pi.sub_apply, hE'.2.2.2.2 y hmem, hE.2.2.2.2 y hmem, sub_self])
  have hsub : K ⊆ Geometry.closedDisk 1 := fun y hy => (show radius y < 1 from hK.2.1 hy).le
  refine hs.trans (Subset.trans ?_ (show exterior (Geometry.closedDisk 1) a ⊆ exterior K a
    from compl_subset_compl.mpr (image_mono hsub)))
  rw [Geometry.exterior_closedDisk _ ha.1, mul_one]
  exact compl_subset_compl.mpr fun y hy =>
    lt_of_le_of_lt (show radius y ≤ a from hy) (ha.2.trans_lt (by norm_num))

theorem divV_sub (hE' : Lift E') (hE : Lift E) (y : Plane) : divV (E' - E) y = 0 := by
  have hd := fderiv_sub (hE'.1.differentiable (by simp) y) (hE.1.differentiable (by simp) y)
  suffices divV (E' - E) y = divV E' y - divV E y by
    rw [this, hE'.2.2.2.1, hE.2.2.2.1, sub_self]
  rw [divV, divV, divV, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Dx, hd]
  rfl

private theorem memLp_smoothTest {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (hf : SmoothTest Ω f) : MemLp f 2 (dx Ω) :=
  (hf.1.continuous.memLp_of_hasCompactSupport (μ := volume) hf.2.1).restrict Ω

private theorem memLp_Dx {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω' : Set Plane} {f : Plane → F} (hf : SmoothTest Ω' f) (i : Fin 2) :
    MemLp (Dx i f) 2 (dx Ω) := by
  have hc : ContDiff ℝ ∞ (Dx i f) :=
    (hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (hc.continuous.memLp_of_hasCompactSupport (μ := volume)
    (hf.2.1.fderiv_apply ℝ (axis i))).restrict Ω

private theorem memLp_grad (hφ : SmoothTest Ω φ) : MemLp (grad φ) 2 (dx Ω) :=
  memLp_pi_iff.mpr fun i => memLp_Dx hφ i

private theorem smoothTest_smul (hφ : SmoothTest Ω φ) (c : ℝ) : SmoothTest Ω (c • φ) := by
  have hs : tsupport (c • φ) ⊆ tsupport φ := tsupport_smul_subset_right (fun _ => c) φ
  exact ⟨hφ.1.const_smul c, hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hφ.2.2⟩

private theorem grad_add {f : Field} (hf : SmoothTest Ω f) (hφ : SmoothTest Ω φ) :
    grad (f + φ) = grad f + grad φ := by
  funext y i
  rw [grad, Dx, fderiv_add (hf.1.differentiable (by simp) y) (hφ.1.differentiable (by simp) y)]
  rfl

/-- Translate every smooth approximant by the same test field. Both L²
errors, including the one for the gradient, remain exactly the same. -/
theorem zeroTrace_add {v : Field} {G : Force} (hv : ZeroTrace Ω v G)
    (hφ : SmoothTest Ω φ) : ZeroTrace Ω (v + φ) (G + grad φ) := by
  obtain ⟨hv, hG, f, hf, hvlim, hGlim⟩ := hv
  refine ⟨hv.add (memLp_smoothTest hφ), hG.add (memLp_grad hφ),
    fun n => f n + φ, fun n => ?_, ?_, ?_⟩
  · exact ⟨(hf n).1.add hφ.1, (hf n).2.1.add hφ.2.1,
      (tsupport_add (f n) φ).trans (union_subset (hf n).2.2 hφ.2.2)⟩
  · simpa only [add_sub_add_right_eq_sub] using hvlim
  · simp_rw [fun n => grad_add (hf n) hφ, add_sub_add_right_eq_sub]
    exact hGlim

private theorem integrable_test {v : Field} (hv : MemLp v 2 (dx Ω))
    {ψ : Plane → ℝ} (hψ : SmoothTest univ ψ) :
    Integrable (fun y => ∑ i, v y i * Dx i ψ y) (dx Ω) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hi : MemLp (fun y => v y i) 2 (dx Ω) :=
    hv.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hi.integrable_mul (memLp_Dx hψ i)

/-- Both pairings against the gradient of a scalar test are integrable by
L² duality, so the whole-plane gradient test is linear on these fields. -/
theorem solenoidal_add_smul {v : Field} (hv : Datum Ω v) (hφ : Datum Ω φ) (c : ℝ) :
    Solenoidal Ω (v + c • φ) := by
  intro ψ hψ
  simp only [Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  rw [integral_add (integrable_test hv.1 hψ) (integrable_test (hφ.1.const_smul c) hψ),
    hv.2 ψ hψ]
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    integral_const_mul, hφ.2 ψ hψ, mul_zero, add_zero]

variable {h : ℝ → ℝ}

private theorem norm_smul_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hh : Start h) (t : ℝ) (x : F) : ‖h t • x‖ ≤ ‖x‖ := by
  have ht := ShiftDrift.start_range hh t
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

private theorem memLp_smul_grad (hh : Start h) (hφ : SmoothTest Ω φ) (T : ℝ) :
    MemLp (fun p : ℝ × Plane => h p.1 • grad φ p.2) 2
      ((volume.restrict (Ioo 0 T)).prod (dx Ω)) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hG := (memLp_grad hφ).comp_snd (volume.restrict (Ioo (0:ℝ) T))
  exact hG.of_le ((hh.1.comp continuous_fst).aestronglyMeasurable.smul hG.aestronglyMeasurable)
    (Eventually.of_forall fun p => norm_smul_le hh p.1 _)

/-- Since the drive takes values in [0,1], the extra cost in the uniform
L² bound is at most the spatial norm of the test field. -/
theorem sup_eLpNorm_add_smul (hh : Start h) (hφ : SmoothTest Ω φ) (v : Flow) (T : ℝ) :
    (⨆ t ∈ Icc (0:ℝ) T, eLpNorm (v t + h t • φ) 2 (dx Ω)) ≤
      (⨆ t ∈ Icc (0:ℝ) T, eLpNorm (v t) 2 (dx Ω)) + eLpNorm φ 2 (dx Ω) := by
  refine iSup₂_le fun t ht => (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun t _ => eLpNorm (v t) 2 (dx Ω)) t ht
  · exact eLpNorm_mono ((memLp_smoothTest hφ).const_smul (h t)).aestronglyMeasurable
      (fun y => norm_smul_le hh t (φ y))

/-- Add a time-dependent multiple of a fixed spatial test field, changing
the weak gradient by the same multiple of the classical gradient. -/
theorem energyClass_add_smul {v : Flow} {T : ℝ} (hv : EnergyClass Ω v T)
    (hh : Start h) (hφ : SmoothTest Ω φ) :
    EnergyClass Ω (fun t => v t + h t • φ) T := by
  obtain ⟨hm, hsup, G, hG, htrace⟩ := hv
  refine ⟨hm.add ?_, (sup_eLpNorm_add_smul hh hφ v T).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hsup, (memLp_smoothTest hφ).eLpNorm_lt_top⟩),
    fun t => G t + h t • grad φ, hG.add (memLp_smul_grad hh hφ T), ?_⟩
  · exact ((hh.1.comp continuous_fst).smul (hφ.1.continuous.comp continuous_snd)).aestronglyMeasurable
  · filter_upwards [htrace] with t ht
    have heq : grad (h t • φ) = h t • grad φ := by
      funext y i
      rw [grad, Dx, fderiv_const_smul (hφ.1.differentiable (by simp) y)]
      rfl
    rw [← heq]
    exact zeroTrace_add ht (smoothTest_smul hφ _)

/-- Changing the lift preserves the weak solution with any initial field.
The momentum equation and weak continuity only involve the original flow. -/
theorem weakSolution {u₀ : Field} {v : Flow} (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hE : Lift E) (hE' : Lift E') (hh : Start h)
    (hv : WeakSolution (exterior K a) E h u₀ v) : WeakSolution (exterior K a) E' h u₀ v := by
  obtain ⟨hc, hinit, hsol, henergy, hmom⟩ := hv
  have hφ := smoothTest_sub hK ha hE' hE
  have hd := Geometry.datum_of_smoothTest hφ (divV_sub hE' hE)
  have heq (t : ℝ) : v t + h t • E' = v t + h t • E + h t • (E' - E) := by
    rw [smul_sub, add_assoc, add_sub_cancel]
  refine ⟨hc, hinit, ?_, ?_, hmom⟩
  · intro t ht
    have hLp : MemLp E 2 (dx (exterior K a)) :=
      (hE.1.continuous.memLp_of_hasCompactSupport (μ := volume) hE.2.1).restrict _
    rw [heq]
    exact solenoidal_add_smul ⟨(hc.1 t ht).add (hLp.const_smul _), hsol t ht⟩ hd _
  · intro T hT
    simp_rw [heq]
    exact energyClass_add_smul (henergy T hT) hh hφ

end Finn.Lift

namespace Finn

/-- The weak solution class for the starting problem is independent of the lift. -/
theorem liftInvariant {K : Set Plane} (hK : Body K) : LiftInvariant K :=
  fun _ ha _ _ hE hE' _ hh _ hv => Lift.weakSolution hK ha hE hE' hh hv

end Finn
