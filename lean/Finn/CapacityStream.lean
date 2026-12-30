-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CapacityEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.Capacity

open Finn.Geometry

/-! The cutoff estimate from separate local bounds on the stream and on
derivatives of the scalar cutoff. No spatial integral estimates are assumed. -/

/-- Classical logarithmic cutoff conditions. The second derivative bound
is multiplied by r to pair it with a stream function of order r. -/
structure Mask (χ : Plane → ℝ) (a D : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  inner : ∀ y ∈ disk a, χ y = 0
  outer : ∀ y, Real.sqrt a ≤ radius y → χ y = 1
  values : ∀ y, χ y ∈ Icc 0 1
  first : ∀ y, a ≤ radius y → radius y ≤ Real.sqrt a →
    ‖streamVelocity χ y‖ ≤ D * (radius y * Real.log (1 / a))⁻¹
  second : ∀ i y, a ≤ radius y → radius y ≤ Real.sqrt a →
    radius y * ‖Dx i (streamVelocity χ) y‖ ≤ D * (radius y * Real.log (1 / a))⁻¹

/-- Fixed-window regularity of a normalized primitive of the free solution.
Only the unit disk needs uniform bounds. Time regularity is stated in terms
of differences so it can include the initial time and discontinuous drifts. -/
structure Regular (ψ : ℝ → Plane → ℝ) (u : Flow) (k M : ℝ) : Prop where
  smooth : ∀ s ∈ Icc 0 k, ContDiff ℝ ∞ (ψ s)
  normalized : ∀ s ∈ Icc 0 k, ψ s 0 = 0
  represents : ∀ s ∈ Icc 0 k, streamVelocity (ψ s) = u s
  velocity : ∀ s ∈ Icc 0 k, ∀ y, radius y ≤ 1 → ‖u s y‖ ≤ M
  gradient : ∀ s ∈ Icc 0 k, ∀ i y, radius y ≤ 1 → ‖Dx i (u s) y‖ ≤ M
  primitive : ∀ s ∈ Icc 0 k, ∀ y, radius y ≤ 1 → ‖ψ s y‖ ≤ M * radius y
  lip : ∀ s ∈ Icc 0 k, ∀ t ∈ Icc 0 k, ∀ y, radius y ≤ 1 →
    ‖u s y - u t y‖ ≤ M * dist s t ∧
    ‖ψ s y - ψ t y‖ ≤ M * dist s t * radius y
  time : ∀ᵐ s ∂volume.restrict (Ioo 0 k), ∀ y, radius y ≤ 1 →
    DifferentiableAt ℝ (fun r => u r y) s ∧ DifferentiableAt ℝ (fun r => ψ r y) s

def Masks : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ χ, Mask χ a D

/-- The only flow in this hypothesis is the translated Gaussian. No small
scale or cutoff appears in it. -/
def FreeStreams : Prop :=
  ∀ g : Field, SmoothTest {0}ᶜ g → (∀ y, divV g y = 0) → ∀ k : ℝ, 0 < k →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h, MeasurableSpeed h → ∀ t : ℝ,
      ∃ ψ, Regular ψ (fun s => freeAdjoint h t s g) k M

variable {a D k M s t : ℝ} {u : Flow} {χ : Plane → ℝ} {ψ : ℝ → Plane → ℝ}
  {y : Plane}

theorem norm_Dx_le (f : Plane → ℝ) (i : Fin 2) (y : Plane) :
    ‖Dx i f y‖ ≤ ‖streamVelocity f y‖ := by
  fin_cases i
  · simpa [streamVelocity] using PiLp.norm_apply_le (streamVelocity f y) 1
  · exact PiLp.norm_apply_le (streamVelocity f y) 0

private theorem stream_mul {f : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) :
    streamVelocity (χ * f) = χ • streamVelocity f + f • streamVelocity χ := by
  funext z
  ext i
  have hd := fderiv_mul (hχ.differentiable (by simp) z) (hf.differentiable (by simp) z)
  fin_cases i <;> simp [streamVelocity, Dx, hd]
  ring

private theorem zero_stream_of_const {c : ℝ} (h : χ =ᶠ[𝓝 y] (fun _ => c)) :
    streamVelocity χ y = 0 := by
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, h.fderiv_eq]

theorem Regular.error_eq (hr : Regular ψ u k M) (hm : Mask χ a D)
    (hs : s ∈ Icc 0 k) :
    (Cut.mk χ ψ).error u s =
      (fun y => 1 - χ y) • u s - ψ s • streamVelocity χ := by
  change u s - streamVelocity (χ * ψ s) = _
  rw [stream_mul hm.smooth (hr.smooth s hs), hr.represents s hs]
  funext z
  change u s z - (χ z • u s z + ψ s z • streamVelocity χ z) =
    (1 - χ z) • u s z - ψ s z • streamVelocity χ z
  rw [sub_smul, one_smul]
  abel

theorem Regular.zero_outside (hr : Regular ψ u k M) (hm : Mask χ a D)
    (hs : s ∈ Icc 0 k) (hy : Real.sqrt a < radius y) :
    (Cut.mk χ ψ).error u s y = 0 := by
  have ho : IsOpen {z : Plane | Real.sqrt a < radius z} :=
    isOpen_lt continuous_const (by unfold radius; fun_prop)
  have h : χ =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) := by
    filter_upwards [ho.mem_nhds hy] with z hz
    exact hm.outer z (le_of_lt hz)
  simp [hr.error_eq hm hs, hm.outer y hy.le, zero_stream_of_const h]

private theorem local_bounds (hm : Mask χ a D) (hD : 1 ≤ D) (ha : a ∈ Ioo 0 1)
    (hy : radius y ≤ Real.sqrt a) :
    ‖1 - χ y‖ ≤ D * profile a y ∧ ‖streamVelocity χ y‖ ≤ D * profile a y ∧
    ∀ i, radius y * ‖Dx i (streamVelocity χ) y‖ ≤ D * profile a y := by
  have h1 : ‖1 - χ y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hm.values y).2)]
    exact sub_le_self _ (hm.values y).1
  by_cases hi : a ≤ radius y
  · have hlog : 0 < Real.log (1 / a) := Real.log_pos ((one_lt_div ha.1).mpr ha.2)
    have hpos := ha.1.trans_le hi
    have hnon : 0 ≤ (radius y * Real.log (1 / a))⁻¹ := by positivity
    have hprof : profile a y = 1 + (radius y * Real.log (1 / a))⁻¹ := by
      simp [profile, hy, hi]
    rw [hprof, mul_add, mul_one]
    have hD' := zero_le_one.trans hD
    refine ⟨h1.trans (hD.trans (le_add_of_nonneg_right (mul_nonneg hD' hnon))),
      (hm.first y hi hy).trans (le_add_of_nonneg_left hD'), fun i => ?_⟩
    exact (hm.second i y hi hy).trans (le_add_of_nonneg_left hD')
  · have ho : IsOpen (disk a) := isOpen_lt (by unfold radius; fun_prop) continuous_const
    have hzero : ∀ z ∈ disk a, streamVelocity χ z = 0 := by
      intro z hz
      exact zero_stream_of_const (c := 0) (eventually_of_mem (ho.mem_nhds hz) hm.inner)
    have hz : y ∈ disk a := lt_of_not_ge hi
    have he : streamVelocity χ =ᶠ[𝓝 y] (fun _ => (0 : Vec)) :=
      eventually_of_mem (ho.mem_nhds hz) hzero
    have hD' := zero_le_one.trans hD
    rw [Real.norm_eq_abs] at h1
    simp [profile, hy, hi, hzero y hz, Dx, he.fderiv_eq, hD', h1.trans hD]

private theorem disk_small (ha : a ∈ Ioo 0 1) (hy : radius y ≤ Real.sqrt a) :
    radius y ≤ 1 :=
  hy.trans (Real.sqrt_le_one.mpr ha.2.le)

private theorem profile_outside (hy : Real.sqrt a < radius y) : profile a y = 0 := by
  simp [profile, hy.not_ge]

private theorem pair_le (hm : Mask χ a D) (hD : 1 ≤ D) (ha : a ∈ Ioo 0 1)
    (hy : radius y ≤ Real.sqrt a) {v : Vec} {w : ℝ}
    (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M * radius y) :
    ‖(1 - χ y) • v - w • streamVelocity χ y‖ ≤ 4 * D * M * profile a y := by
  obtain ⟨hc, hχ, _⟩ := local_bounds hm hD ha hy
  have hM := (norm_nonneg _).trans hv
  have h' := hw.trans (mul_le_of_le_one_right hM (disk_small ha hy))
  have hnon := (norm_nonneg _).trans hc
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul hc hv (norm_nonneg _) hnon)
    (mul_le_mul h' hχ (norm_nonneg _) hM)).trans ?_
  linarith only [mul_nonneg hM hnon]

theorem Regular.value_le (hr : Regular ψ u k M) (hm : Mask χ a D)
    (hD : 1 ≤ D) (ha : a ∈ Ioo 0 1) (hs : s ∈ Icc 0 k) (y : Plane) :
    ‖(Cut.mk χ ψ).error u s y‖ ≤ 4 * D * M * profile a y := by
  rcases le_or_gt (radius y) (Real.sqrt a) with hy | hy
  · rw [hr.error_eq hm hs]
    exact pair_le hm hD ha hy (hr.velocity s hs y (disk_small ha hy))
      (hr.primitive s hs y (disk_small ha hy))
  · simp [hr.zero_outside hm hs hy, profile_outside hy]

theorem Regular.lipschitz (hr : Regular ψ u k M) (hm : Mask χ a D)
    (hD : 1 ≤ D) (ha : a ∈ Ioo 0 1) (hk : 0 ≤ k) (y : Plane) :
    LipschitzOnWith
      ⟨4 * D * M * profile a y,
        (norm_nonneg _).trans (hr.value_le hm hD ha ⟨le_rfl, hk⟩ y)⟩
      (fun s => (Cut.mk χ ψ).error u s y) (Icc 0 k) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [dist_eq_norm]
  rcases le_or_gt (radius y) (Real.sqrt a) with hy | hy
  · obtain ⟨hu, hψ⟩ := hr.lip s hs t ht y (disk_small ha hy)
    rw [hr.error_eq hm hs, hr.error_eq hm ht]
    change ‖((1 - χ y) • u s y - ψ s y • streamVelocity χ y) -
      ((1 - χ y) • u t y - ψ t y • streamVelocity χ y)‖ ≤
      4 * D * M * profile a y * dist s t
    rw [sub_sub_sub_comm, ← smul_sub, ← sub_smul]
    exact (pair_le hm hD ha hy hu hψ).trans_eq (by ring)
  · simp [hr.zero_outside hm hs hy, hr.zero_outside hm ht hy, profile_outside hy]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg

theorem Regular.gradient_eq (hr : Regular ψ u k M) (hm : Mask χ a D)
    (hs : s ∈ Icc 0 k) (i : Fin 2) (y : Plane) :
    Dx i ((Cut.mk χ ψ).error u s) y =
      ((1 - χ y) • Dx i (u s) y + (-Dx i χ y) • u s y) -
      (ψ s y • Dx i (streamVelocity χ) y + Dx i (ψ s) y • streamVelocity χ y) := by
  have hd : DifferentiableAt ℝ (fun z => 1 - χ z) y :=
    (differentiableAt_const _).sub (hm.smooth.differentiable (by simp) y)
  have hv := (smooth_streamVelocity hm.smooth).differentiable (by simp) y
  have hu : DifferentiableAt ℝ (u s) y := by
    rw [← hr.represents s hs]
    exact (smooth_streamVelocity (hr.smooth s hs)).differentiable (by simp) y
  have hψ := (hr.smooth s hs).differentiable (by simp) y
  rw [hr.error_eq hm hs, Dx, fderiv_sub (hd.smul hu) (hψ.smul hv),
    fderiv_smul hd hu, fderiv_smul hψ hv, fderiv_const_sub]
  rfl

theorem Regular.gradient_le (hr : Regular ψ u k M) (hm : Mask χ a D)
    (hD : 1 ≤ D) (ha : a ∈ Ioo 0 1) (hs : s ∈ Icc 0 k) (i : Fin 2) (y : Plane) :
    ‖Dx i ((Cut.mk χ ψ).error u s) y‖ ≤ 4 * D * M * profile a y := by
  rcases le_or_gt (radius y) (Real.sqrt a) with hy | hy
  · have hy' := disk_small ha hy
    obtain ⟨hc, hχ, hχ'⟩ := local_bounds hm hD ha hy
    have hnon := (norm_nonneg _).trans hc
    have hu := hr.velocity s hs y hy'
    have hM := (norm_nonneg _).trans hu
    have hψ : ‖Dx i (ψ s) y‖ ≤ M := by
      apply (norm_Dx_le ..).trans
      rw [hr.represents s hs]
      exact hu
    have hh : ‖ψ s y‖ * ‖Dx i (streamVelocity χ) y‖ ≤ M * (D * profile a y) := by
      refine (mul_le_mul_of_nonneg_right (hr.primitive s hs y hy') (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hχ' i) hM
    rw [hr.gradient_eq hm hs]
    refine (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) (norm_add_le ..)).trans ?_)
    simp only [norm_smul, norm_neg]
    refine (add_le_add (add_le_add
      (mul_le_mul hc (hr.gradient s hs i y hy') (norm_nonneg _) hnon)
      (mul_le_mul ((norm_Dx_le ..).trans hχ) hu (norm_nonneg _) hnon))
      (add_le_add hh (mul_le_mul hψ hχ (norm_nonneg _) hM))).trans_eq ?_
    ring
  · have ho : IsOpen {z : Plane | Real.sqrt a < radius z} :=
      isOpen_lt continuous_const (by unfold radius; fun_prop)
    have hz : (Cut.mk χ ψ).error u s =ᶠ[𝓝 y] (fun _ => (0 : Vec)) := by
      filter_upwards [ho.mem_nhds hy] with z hz
      exact hr.zero_outside hm hs hz
    simp [Dx, hz.fderiv_eq, profile_outside hy]

theorem Regular.valid (hr : Regular ψ u k M) (hm : Mask χ a D)
    (hD : 1 ≤ D) (ha : a ∈ Ioo 0 1) (hk : 0 ≤ k) :
    (Cut.mk χ ψ).Valid a k u := by
  refine ⟨hm.smooth, hm.inner, hm.outer, hr.smooth, hr.normalized, hr.represents,
    fun y => ⟨_, hr.lipschitz hm hD ha hk y⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hr.time] with s hs htime
  intro y
  have hn := Icc_mem_nhds hs.1 hs.2
  rcases le_or_gt (radius y) (Real.sqrt a) with hy | hy
  · obtain ⟨hu, hψ⟩ := htime y (disk_small ha hy)
    have hd : DifferentiableAt ℝ
        (fun r => (1 - χ y) • u r y - ψ r y • streamVelocity χ y) s :=
      ((differentiableAt_const (1 - χ y)).smul hu).sub
        (hψ.smul (differentiableAt_const (streamVelocity χ y)))
    apply hd.congr_of_eventuallyEq
    filter_upwards [hn] with r hr'
    rw [hr.error_eq hm hr']
    rfl
  · apply (differentiableAt_const (0 : Vec)).congr_of_eventuallyEq
    filter_upwards [hn] with r hr'
    exact hr.zero_outside hm hr' hy

/-- Put the local estimates together. The time derivative is bounded by
the pointwise Lipschitz constant at each interior lag. -/
theorem Regular.bounds (hr : Regular ψ u k M) (hm : Mask χ a D)
    (hD : 1 ≤ D) (ha : a ∈ Ioo 0 1) (hk : 0 ≤ k) :
    Bounds a k (4 * D * M) ((Cut.mk χ ψ).error u) := by
  refine ⟨fun _ => hr.value_le hm hD ha, fun _ => hr.gradient_le hm hD ha, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  intro y
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2) (hr.lipschitz hm hD ha hk y)

theorem cutoffs_of_streams (hm : Masks) (hf : FreeStreams) : Cutoffs := by
  intro g hg hd k hk
  obtain ⟨D, hD, hmask⟩ := hm
  obtain ⟨M, hM, hstream⟩ := hf g hg hd k hk
  have hD' := zero_le_one.trans hD
  refine ⟨4 * D * M, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hmask] with a ha hm
  obtain ⟨χ, hχ⟩ := hm
  intro h hh t
  obtain ⟨ψ, hψ⟩ := hstream h hh t
  exact ⟨⟨χ, ψ⟩, hψ.valid hχ hD ha hk.le, hψ.bounds hχ hD ha hk.le⟩

end Finn.Capacity
