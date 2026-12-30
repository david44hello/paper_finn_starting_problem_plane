-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestGaussian
public import Finn.ExtensionDerivative
public import Finn.FreeLiftKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

open Adjoint Capacity

variable {Ω : Set Plane} {h : Speed} {r s t : ℝ} {g : Field}

theorem smooth_dx (hg : SmoothTest Ω g) (i : Fin 2) : SmoothTest Ω (Dx i g) :=
  ⟨(hg.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hg.2.1.fderiv_apply ℝ (axis i), (tsupport_fderiv_apply_subset ℝ _).trans hg.2.2⟩

private theorem diff_smul_integrable {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    (hg : SmoothTest Ω g) : Integrable (fun y => q y • g y) :=
  (hq.continuous.smul hg.1.continuous).integrable_of_hasCompactSupport hg.2.1.smul_left

private theorem move_dx {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    (hg : SmoothTest Ω g) (i : Fin 2) :
    (∫ y, q y • Dx i g y) = -(∫ y, Dx i q y • g y) :=
  integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := q) (g := g) (v := axis i)
    (diff_smul_integrable ((hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) hg)
    (diff_smul_integrable hq (smooth_dx hg i)) (diff_smul_integrable hq hg)
    (fun y _ => hq.differentiable (by simp) y)
    (fun y _ => hg.1.differentiable (by simp) y)

private theorem kernel_id (hs : 0 < s) (x z : Plane) :
    let q := FreeLift.kernel s 0 x
    Extension.densityRate s (x-z) = Dx 0 (Dx 0 q) z + Dx 1 (Dx 1 q) z := by
  have h := FreeLift.backward (fun _ => 0) (t := s) hs x z
  simp only [FreeLift.rate, FreeLift.displacement, intervalIntegral.integral_zero,
    sub_zero, mul_zero, zero_mul, zero_div, add_zero, neg_zero, zero_sub,
    show ((0, 0) : Plane) = 0 by rfl] at h
  have he : radius (x-z) ^ 2 = (z.1-x.1)^2 + (z.2-x.2)^2 := by
    rw [radius, Real.sq_sqrt (by positivity)]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hk : heatDensity s (x-z) = FreeLift.kernel s 0 x z := by
    have he' : radius (x-z) = radius (z-x) := by
      simp only [radius, Prod.fst_sub, Prod.snd_sub]
      congr 1
      ring
    simp only [FreeLift.kernel, show ((0,0) : Plane) = 0 by rfl, add_zero, heatDensity, he']
  dsimp only
  rw [Extension.densityRate, hk, he]
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  rw [← neg_inj, ← h]
  field_simp
  ring

/-- Move both spatial derivatives of the Gaussian onto the compact datum. -/
theorem heat_rate (hg : SmoothTest Ω g) (hs : 0 < s) (x : Plane) :
    Extension.rate g s x = Extension.heat (Dx 0 (Dx 0 g)) s x +
      Extension.heat (Dx 1 (Dx 1 g)) s x := by
  let q := FreeLift.kernel s 0 x
  have hq := FreeLift.smooth_kernel s 0 x
  have hd (i) : ContDiff ℝ ∞ (Dx i q) :=
    (hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdd (i) : ContDiff ℝ ∞ (Dx i (Dx i q)) :=
    ((hd i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hh (z : Plane) : heatDensity s (x-z) = q z := by
    have he : radius (x-z) ^ 2 = radius (z-x) ^ 2 := by
      rw [radius, radius, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    simp only [q, FreeLift.kernel, show ((0,0) : Plane) = 0 by rfl, add_zero, heatDensity, he]
  have hi (i : Fin 2) : Extension.heat (Dx i (Dx i g)) s x =
      ∫ z, Dx i (Dx i q) z • g z := by
    unfold Extension.heat
    simp_rw [hh]
    rw [move_dx hq (smooth_dx hg i), move_dx (hd i) hg, neg_neg]
  rw [hi 0, hi 1, ← integral_add (diff_smul_integrable (hdd 0) hg)
    (diff_smul_integrable (hdd 1) hg), Extension.rate]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [kernel_id hs, add_smul]

/-- Joint smoothness at positive lags for compact data supported in any
open set. As in Capacity.heat_joint, only the compact support is relevant. -/
private theorem heat_joint (hg : SmoothTest Ω g) :
    ContDiffOn ℝ ∞ (Function.uncurry (Extension.heat g)) (Ioi (0 : ℝ) ×ˢ univ) := by
  let U := Ioi (0 : ℝ) ×ˢ (univ : Set Plane)
  let F := fun (p : ℝ × Plane) (z : Plane) => heatDensity p.1 (p.2 - z) • g z
  have hc : IsCompact (tsupport g) := hg.2.1
  have ho : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hf : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ tsupport g) := by
    have hq : ∀ y : Plane, radius y ^ 2 = y.1 ^ 2 + y.2 ^ 2 :=
      fun y => Real.sq_sqrt (by positivity)
    have hker : ContDiffOn ℝ ∞ (fun p : (ℝ × Plane) × Plane =>
        heatDensity p.1.1 (p.1.2 - p.2)) (U ×ˢ tsupport g) := by
      simp only [heatDensity, hq]
      have hp : ∀ p ∈ U ×ˢ tsupport g, 0 < p.1.1 := fun _ h => h.1.1
      fun_prop (disch := intros; have := hp _ (by assumption); positivity)
    exact hker.smul (hg.1.comp (contDiff_snd (E := ℝ × Plane))).contDiffOn
  have h := ContDiffOn.parametric_integral (μ := volume) (f := F) ho hc
    Subset.rfl hf hc.measure_lt_top.ne
  refine h.congr fun p _ => ?_
  change Extension.heat g p.1 p.2 = _
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  simp [F, image_eq_zero_of_notMem_tsupport hz]

theorem drift_deriv (hh : MeasurableSpeed h) (t : ℝ) (hr : 0 < r) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 r), HasDerivAt (drift h t) (h (t-s)) s := by
  have h' : MeasurableSpeed (fun s => h (t-s)) :=
    ⟨hh.1.comp (measurable_const.sub measurable_id), fun _ => hh.2 _⟩
  have hi := (ShiftDrift.intervalIntegrable h'.1 h'.2 0 r).ae_hasDerivAt_integral
  have he : drift h t = fun s => ∫ x in (0 : ℝ)..s, h (t-x) := by
    funext s
    rw [intervalIntegral.integral_comp_sub_left h, sub_zero]
    rfl
  rw [he]
  filter_upwards [ae_restrict_of_ae hi, ae_restrict_mem measurableSet_Ioo] with s hs hm
  rw [uIcc_of_le hr.le] at hs
  exact hs (Ioo_subset_Icc_self hm) 0 (left_mem_Icc.mpr hr.le)

private def shiftHeat (g : Field) (y : Plane) (p : Plane) :=
  Extension.heat g p.1 (y + (p.2,0))

private theorem shift_eq (g : Field) (h : Speed) (t : ℝ) (hs : 0 < s) (y : Plane) :
    freeAdjoint h t s g y = shiftHeat g y (s, drift h t s) := by
  rw [freeAdjoint, ite_eq_right hs.ne']
  rfl

theorem free_smooth (hg : SmoothTest Ω g) (h : Speed) (t : ℝ) (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (freeAdjoint h t s g) := by
  rcases hs.eq_or_lt with hz|hp
  · subst s
    simpa only [show freeAdjoint h t 0 g = g by ext; simp [freeAdjoint]] using hg.1
  rw [funext (shift_eq g h t hp)]
  apply contDiffOn_univ.mp
  let L := fun y : Plane => (s, y + (drift h t s, 0))
  have hc : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have he := (heat_joint hg).comp (s := univ) hc.contDiffOn
    (show MapsTo L univ (Ioi 0 ×ˢ univ) from fun _ _ => ⟨hp, mem_univ _⟩)
  exact he

private theorem shift_diff (hg : SmoothTest Ω g) (y : Plane) {p : Plane} (hp : 0 < p.1) :
    DifferentiableAt ℝ (shiftHeat g y) p := by
  have hU : Ioi (0 : ℝ) ×ˢ (univ : Set Plane) ∈ 𝓝 (p.1, y + (p.2,0)) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
  have he := ((heat_joint hg).contDiffAt hU).differentiableAt (by simp) |>.comp p
    (show DifferentiableAt ℝ (fun q : Plane => (q.1, y + (q.2,0))) p by fun_prop)
  exact he

private theorem shift_first (hg : SmoothTest Ω g) (y : Plane) {p : Plane} (hp : 0 < p.1) :
    fderiv ℝ (shiftHeat g y) p (1,0) =
      shiftHeat (Dx 0 (Dx 0 g)) y p + shiftHeat (Dx 1 (Dx 1 g)) y p := by
  have h := (shift_diff hg y hp).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hu : MemLp g 2 volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  exact (h.unique (Extension.heat_rate hu hp (y + (p.2,0))).2).trans (heat_rate hg hp _)

private theorem shift_second (hg : SmoothTest Ω g) (y : Plane) {p : Plane} (hp : 0 < p.1) :
    fderiv ℝ (shiftHeat g y) p (0,1) = shiftHeat (Dx 0 g) y p := by
  let x := y + (p.2,0)
  have h := (shift_diff hg y hp).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hz (f : Field) : freeAdjoint 0 0 p.1 f = Extension.heat f p.1 := by
    funext z
    rw [shift_eq f 0 0 hp]
    simp only [shiftHeat, drift, Pi.zero_apply, intervalIntegral.integral_zero,
      show ((0,0) : Plane) = 0 from rfl, add_zero]
  have hd := free_dx hg 0 0 hp.le 0
  rw [hz, hz] at hd
  have hsm := free_smooth hg 0 0 hp.le
  rw [hz] at hsm
  have hh := (hsm.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt p.2
    (((hasDerivAt_id' p.2).prodMk (hasDerivAt_const p.2 (0 : ℝ))).const_add y)
  exact (h.unique hh).trans (congrFun hd x)

theorem free_derivative (hh : MeasurableSpeed h) (hg : SmoothTest Ω g) (t : ℝ) (hr : 0 < r) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 r), ∀ y,
      HasDerivAt (fun w => freeAdjoint h t w g y)
        (lap (freeAdjoint h t s g) y - reversed h t s • Dx 0 (freeAdjoint h t s g) y) s := by
  filter_upwards [drift_deriv hh t hr, ae_restrict_mem measurableSet_Ioo] with s hd hs
  intro y
  have hp : 0 < (s, drift h t s).1 := hs.1
  have ha := (shift_diff hg y hp).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk hd)
  rw [show ((1, h (t-s)) : Plane) = (1,0) + h (t-s) • ((0,1) : Plane) by ext <;> simp,
    map_add, map_smul, shift_first hg y hp, shift_second hg y hp] at ha
  rw [lap, Fin.sum_univ_two, free_dx hg h t hs.1.le 0, free_dx hg h t hs.1.le 1,
    free_dx (smooth_dx hg 0) h t hs.1.le, free_dx (smooth_dx hg 1) h t hs.1.le,
    reversed, neg_smul, sub_neg_eq_add]
  simp_rw [← shift_eq _ h t hs.1 y] at ha
  apply ha.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs.1] with w hw
  exact shift_eq g h t hw y

private theorem shift_bound (hg : SmoothTest Ω g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y p, 0 < p.1 → ‖shiftHeat g y p‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := free_bounded hg 0 0
  refine ⟨C, hC, fun y p hp => ?_⟩
  have hh := hb p.1 hp.le (y + (p.2,0))
  rw [shift_eq g 0 0 hp] at hh
  simpa only [shiftHeat, drift, Pi.zero_apply, intervalIntegral.integral_zero,
    show ((0,0) : Plane) = 0 from rfl, add_zero] using! hh

theorem free_lip (hh : MeasurableSpeed h) (hg : SmoothTest Ω g) (t r : ℝ) (y : Plane) :
    ∃ L, LipschitzOnWith L (fun s => freeAdjoint h t s g y) (Icc 0 r) := by
  obtain ⟨A, hA, ha⟩ := shift_bound (smooth_dx (smooth_dx hg 0) 0)
  obtain ⟨B, hB, hb⟩ := shift_bound (smooth_dx (smooth_dx hg 1) 1)
  obtain ⟨C, hC, hc⟩ := shift_bound (smooth_dx hg 0)
  let L : ℝ≥0 := ⟨A + B + C, by positivity⟩
  have hl : LipschitzOnWith L (shiftHeat g y) (Ioi (0:ℝ) ×ˢ univ) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun p hp => shift_diff hg y hp.1) ?_ ((convex_Ioi _).prod convex_univ)
    intro p hp
    change ‖fderiv ℝ (shiftHeat g y) p‖ ≤ A + B + C
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    have he : z = z.1 • ((1,0) : Plane) + z.2 • ((0,1) : Plane) := by ext <;> simp
    conv_lhs => rw [he, map_add, map_smul, map_smul, shift_first hg y hp.1, shift_second hg y hp.1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, add_mul, mul_comm (A + B), mul_comm C]
    exact add_le_add (mul_le_mul (norm_fst_le z) ((norm_add_le _ _).trans
      (add_le_add (ha y p hp.1) (hb y p hp.1))) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le z) (hc y p hp.1) (norm_nonneg _) (norm_nonneg _))
  have hl' : LipschitzOnWith L (fun s => freeAdjoint h t s g y) (Ioi 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx w hw
    rw [shift_eq g h t hx, shift_eq g h t hw]
    refine (hl.dist_le_mul (x, drift h t x) ⟨hx, mem_univ _⟩
      (w, drift h t w) ⟨hw, mem_univ _⟩).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Prod.dist_eq]
    exact max_le le_rfl (by simpa using (drift_lipschitz hh t).dist_le_mul x w)
  have hcl := hl'.closure (by rw [closure_Ioi]; exact free_continuousOn hh t hg y)
  rw [closure_Ioi] at hcl
  exact ⟨L, hcl.mono Icc_subset_Ici_self⟩

end Finn.EnergyTest
