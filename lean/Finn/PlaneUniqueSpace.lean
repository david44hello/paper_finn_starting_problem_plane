-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneUnique
public import Finn.CurlFlowTrace
public import Finn.HeatPairSpec

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution
namespace Finn.PlaneUnique
open Vorticity

/-! Spatial regularity of the curl pairing in the translation variable.
Here the test is translated by **adding** x. All spatial derivatives on
the test therefore retain their signs. -/

variable {s t r : ℝ} {p : ℝ≥0∞} {w : Flow} {g : Scalar}

/-- Pair a velocity with a translated scalar curl test. -/
def M (w : Flow) (g : Scalar) (r : ℝ) (x : Plane) : ℝ :=
  ∫ y, curlTerm (w r y) (fun z => g (z + x)) y

theorem test_Dx (hg : SmoothTest univ g) (i : Fin 2) : SmoothTest univ (Dx i g) :=
  ⟨smooth_Dx hg.1 i, hg.2.1.fderiv_apply ℝ (axis i), subset_univ _⟩

theorem test_add (hg : SmoothTest univ g) (x : Plane) :
    SmoothTest univ (fun z => g (z + x)) :=
  ⟨hg.1.comp (contDiff_id.add contDiff_const),
    hg.2.1.comp_homeomorph (Homeomorph.addRight x), subset_univ _⟩

theorem Dx_test_add (hg : SmoothTest univ g) (x : Plane) (i : Fin 2) :
    Dx i (fun z => g (z + x)) = fun z => Dx i g (z + x) := by
  funext y
  have h := ((hg.1.differentiable (by simp) (y + x)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).add_const x))
  change HasFDerivAt (fun z => g (z + x)) _ y at h
  simp [Dx, h.fderiv]

private def flip (u : Field) (i : Fin 2) : Scalar := fun y => u (-y) i

private theorem flip_mem {u : Field} (hu : MemLp u p volume) (i : Fin 2) :
    MemLp (flip u i) p volume :=
  (hu.eval_piLp i).comp_measurePreserving (Measure.measurePreserving_neg volume)

private theorem M_eq (hp : 1 ≤ p) (hw : MemLp (w r) p volume) (hg : SmoothTest univ g) :
    M w g r = regularize (flip (w r) 0) (Dx 1 g) - regularize (flip (w r) 1) (Dx 0 g) := by
  funext x
  have h (i j : Fin 2) := integrable_mul_Dx ((hw.eval_piLp i).locallyIntegrable hp)
    (test_add hg x) j
  have he (i j : Fin 2) : regularize (flip (w r) i) (Dx j g) x =
      ∫ y, w r y i * Dx j (fun z => g (z + x)) y := by
    rw [regularize, convolution_mul, ← integral_neg_eq_self
      (fun y => flip (w r) i y * Dx j g (x-y)) volume, Dx_test_add hg]
    simp [flip, add_comm]
  rw [M, Pi.sub_apply, he, he, ← integral_sub (h 0 1) (h 1 0)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [curlTerm, U, Fin.sum_univ_two]
  ring

private theorem smooth_reg (hp : 1 ≤ p) (hw : MemLp (w r) p volume)
    (hg : SmoothTest univ g) (i j : Fin 2) :
    ContDiff ℝ ∞ (regularize (flip (w r) i) (Dx j g)) :=
  (test_Dx hg j).2.1.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    ((flip_mem hw i).locallyIntegrable hp) (test_Dx hg j).1

theorem M_smooth (hp : 1 ≤ p) (hw : ∀ q ∈ Icc s t, MemLp (w q) p volume)
    (hg : SmoothTest univ g) (r : ℝ) (hr : r ∈ Icc s t) : ContDiff ℝ ∞ (M w g r) := by
  rw [M_eq hp (hw r hr) hg]
  exact (smooth_reg hp (hw r hr) hg 0 1).sub (smooth_reg hp (hw r hr) hg 1 0)

private theorem Dx_sub {f : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    Dx i (f - g) = Dx i f - Dx i g := by
  have hn : ContDiff ℝ ∞ (-g) := hg.neg
  have he : Dx i (-g) = -Dx i g := by simpa using Dx_scale hg (-1) i
  rw [sub_eq_add_neg, Dx_add hf hn, he, sub_eq_add_neg]

theorem M_Dx (hp : 1 ≤ p) (hw : MemLp (w r) p volume) (hg : SmoothTest univ g)
    (i : Fin 2) : Dx i (M w g r) = M w (Dx i g) r := by
  rw [M_eq hp hw hg, M_eq hp hw (test_Dx hg i),
    Dx_sub (smooth_reg hp hw hg _ _) (smooth_reg hp hw hg _ _)]
  have he (j k : Fin 2) :
      Dx i (regularize (flip (w r) j) (Dx k g)) = regularize (flip (w r) j) (Dx k (Dx i g)) := by
    funext x
    rw [deriv_regularize ((flip_mem hw j).locallyIntegrable hp) (test_Dx hg k),
      Dx_comm hg.1 i k]
  rw [he, he]

theorem M_Dxx (hp : 1 ≤ p) (hw : MemLp (w r) p volume) (hg : SmoothTest univ g)
    (i j : Fin 2) : Dx j (Dx i (M w g r)) = M w (Dx j (Dx i g)) r := by
  rw [M_Dx hp hw hg, M_Dx hp hw (test_Dx hg i)]


private theorem reg_bound {u : Field} {B : ℝ≥0∞} (hp : 1 ≤ p) (hu : MemLp u p volume)
    (hB : B < ⊤) (hb : eLpNorm u p volume ≤ B) (hg : SmoothTest univ g) (i : Fin 2)
    (x : Plane) :
    ‖regularize (flip u i) g x‖ ≤
      (‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * B * eLpNorm g p.conjExponent volume).toReal := by
  have : p.HolderConjugate p.conjExponent := .conjExponent hp
  have hk : MemLp g p.conjExponent volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  have hm := (hu.eval_piLp i).aestronglyMeasurable
  have hle : eLpNorm (flip u i) p volume ≤ B := by
    refine le_trans (eLpNorm_comp_measurePreserving hm (Measure.measurePreserving_neg volume)).le
      (le_trans ?_ hb)
    exact eLpNorm_mono hm (fun y => PiLp.norm_apply_le (u y) i)
  have hh := eNorm_convolution_le (p := p) (q := p.conjExponent)
    (ContinuousLinearMap.mul ℝ ℝ) (flip_mem hu i).aestronglyMeasurable
    hk.aestronglyMeasurable x
  rw [← toReal_eNorm]
  apply ENNReal.toReal_mono (by finiteness)
  exact hh.trans (mul_le_mul_left (mul_le_mul_right hle _) _)

/-- Each test admits a uniform bound by Hölder's inequality. -/
theorem M_bounded (hp : 1 ≤ p) (hw : ∀ r ∈ Icc s t, MemLp (w r) p volume)
    (hb : (⨆ r ∈ Icc s t, eLpNorm (w r) p volume) < ⊤)
    (hg : SmoothTest univ g) : ∃ C : ℝ, ∀ r ∈ Icc s t, ∀ x, ‖M w g r x‖ ≤ C := by
  let B := ⨆ r ∈ Icc s t, eLpNorm (w r) p volume
  let K (i : Fin 2) :=
    (‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * B * eLpNorm (Dx i g) p.conjExponent volume).toReal
  refine ⟨K 1 + K 0, fun r hr x => ?_⟩
  have hle : eLpNorm (w r) p volume ≤ B := le_iSup₂_of_le r hr le_rfl
  rw [M_eq hp (hw r hr) hg, Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add
    (reg_bound hp (hw r hr) hb hle (test_Dx hg 1) 0 x)
    (reg_bound hp (hw r hr) hb hle (test_Dx hg 0) 1 x))

/-- Simultaneous bound as required by `HeatPair.Data.bound`. -/
theorem M_bound (hp : 1 ≤ p) (hw : ∀ r ∈ Icc s t, MemLp (w r) p volume)
    (hb : (⨆ r ∈ Icc s t, eLpNorm (w r) p volume) < ⊤)
    (hg : SmoothTest univ g) :
    ∃ C : ℝ, ∀ r ∈ Icc s t, ∀ x, |M w g r x| ≤ C ∧
      (∀ i, |Dx i (M w g r) x| ≤ C) ∧ (∀ i j, |Dx j (Dx i (M w g r)) x| ≤ C) := by
  obtain ⟨A,ha⟩ := M_bounded hp hw hb hg
  choose B hB using fun i => M_bounded hp hw hb (test_Dx hg i)
  choose D hD using fun k : Fin 2 × Fin 2 => M_bounded hp hw hb
    (test_Dx (test_Dx hg k.1) k.2)
  obtain ⟨b,hb'⟩ := (finite_range B).bddAbove
  obtain ⟨d,hd'⟩ := (finite_range D).bddAbove
  refine ⟨max A (max b d), fun r hr x => ?_⟩
  simp only [← Real.norm_eq_abs]
  refine ⟨(ha r hr x).trans (le_max_left _ _), fun i => ?_, fun i j => ?_⟩
  · rw [M_Dx hp (hw r hr) hg]
    exact (hB i r hr x).trans ((hb' (mem_range_self i)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [M_Dxx hp (hw r hr) hg]
    exact (hD (i,j) r hr x).trans ((hd' (mem_range_self (i,j))).trans
      ((le_max_right _ _).trans (le_max_right _ _)))


private theorem norm_deriv_le {f : Scalar} {C : ℝ} (y : Plane)
    (hd : ∀ i, |Dx i f y| ≤ C) : ‖fderiv ℝ f y‖ ≤ C + C := by
  have hn : 0 ≤ C := (abs_nonneg _).trans (hd 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hz : z.1 • axis 0 + z.2 • axis 1 = z := by ext <;> simp [axis]
  conv_lhs => rw [← hz]
  rw [map_add, map_smul, map_smul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul ((Real.norm_eq_abs _).trans_le (hd 0)) (norm_fst_le z)
      (norm_nonneg _) hn
  · rw [norm_smul, mul_comm]
    exact mul_le_mul ((Real.norm_eq_abs _).trans_le (hd 1)) (norm_snd_le z)
      (norm_nonneg _) hn

/-- Time continuity on each fixed translated test and a single spatial
Lipschitz bound give joint continuity up to both ends of the strip. -/
theorem M_continuousOn (hp : 1 ≤ p) (hw : ∀ r ∈ Icc s t, MemLp (w r) p volume)
    (hb : (⨆ r ∈ Icc s t, eLpNorm (w r) p volume) < ⊤)
    (hc : CurlFlow.curlContinuous (Icc s t) w) (hg : SmoothTest univ g) :
    ContinuousOn (Function.uncurry (M w g)) (Icc s t ×ˢ (univ : Set Plane)) := by
  obtain ⟨C,hC⟩ := M_bound hp hw hb hg
  have hLip (r) (hr : r ∈ Icc s t) (x y : Plane) :
      ‖M w g r y - M w g r x‖ ≤ (C+C) * ‖y-x‖ :=
    (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (M_smooth hp hw hg r hr).differentiable (by simp) z)
      (fun z _ => norm_deriv_le z (hC r hr z).2.1) (mem_univ x) (mem_univ y)
  rintro ⟨r,x⟩ h
  let S := Icc s t ×ˢ (univ : Set Plane)
  have ha : ContinuousOn (fun z : ST => M w g z.1 x) S :=
    (hc _ (test_add hg x)).comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hl : Tendsto (fun z : ST => (C+C) * ‖z.2-x‖) (𝓝[S] (r,x)) (𝓝 0) := by
    have hq : Continuous (fun z : ST => (C+C) * ‖z.2-x‖) := by fun_prop
    simpa using (hq.continuousWithinAt (x := (r,x)) (s := S)).tendsto
  have hz : Tendsto (fun z : ST => M w g z.1 z.2 - M w g z.1 x) (𝓝[S] (r,x)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_const_nhds.squeeze' hl (Eventually.of_forall fun _ => norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using hLip z.1 hz.1 x z.2
  simpa only [ContinuousWithinAt, Function.uncurry_def, sub_add_cancel, zero_add] using
    (hz.add (ha (r,x) h).tendsto)

private theorem joint_on {F : ℝ → Scalar} (hc : ContinuousOn (Function.uncurry F)
    (Icc s t ×ˢ (univ : Set Plane))) : HeatPair.Joint s t F := by
  rw [HeatPair.Joint, Measure.restrict_prod_eq_prod_univ]
  exact (hc.mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))).aestronglyMeasurable
    (measurableSet_Ioo.prod MeasurableSet.univ)

theorem M_joint_dx (hp : 1 ≤ p) (hw : ∀ r ∈ Icc s t, MemLp (w r) p volume)
    (hb : (⨆ r ∈ Icc s t, eLpNorm (w r) p volume) < ⊤)
    (hc : CurlFlow.curlContinuous (Icc s t) w) (hg : SmoothTest univ g) (i : Fin 2) :
    HeatPair.Joint s t (fun r => Dx i (M w g r)) := by
  apply joint_on
  exact (M_continuousOn hp hw hb hc (test_Dx hg i)).congr
    (fun z hz => congrFun (M_Dx hp (hw z.1 hz.1) hg i) z.2)

theorem M_joint_dxx (hp : 1 ≤ p) (hw : ∀ r ∈ Icc s t, MemLp (w r) p volume)
    (hb : (⨆ r ∈ Icc s t, eLpNorm (w r) p volume) < ⊤)
    (hc : CurlFlow.curlContinuous (Icc s t) w) (hg : SmoothTest univ g) (i j : Fin 2) :
    HeatPair.Joint s t (fun r => Dx j (Dx i (M w g r))) := by
  apply joint_on
  exact (M_continuousOn hp hw hb hc (test_Dx (test_Dx hg i) j)).congr
    (fun z hz => congrFun (M_Dxx hp (hw z.1 hz.1) hg i j) z.2)


theorem M_Dx_shift (hp : 1 ≤ p) (hw : MemLp (w r) p volume) (hg : SmoothTest univ g)
    (i : Fin 2) (x : Plane) :
    Dx i (M w g r) x = ∫ y, curlTerm (w r y) (Dx i (fun z => g (z + x))) y := by
  rw [M_Dx hp hw hg, Dx_test_add hg]
  rfl

theorem M_Dxx_shift (hp : 1 ≤ p) (hw : MemLp (w r) p volume) (hg : SmoothTest univ g)
    (i j : Fin 2) (x : Plane) :
    Dx j (Dx i (M w g r)) x =
      ∫ y, curlTerm (w r y) (Dx j (Dx i (fun z => g (z + x)))) y := by
  rw [M_Dxx hp hw hg, Dx_test_add hg, Dx_test_add (test_Dx hg i)]
  rfl

end Finn.PlaneUnique
