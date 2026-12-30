-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CapacityHeat
public import Finn.CapacityMask
public import Finn.SmallMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.Capacity

open Finn.Adjoint

/-! Uniform Lipschitz continuity in elapsed time, including the initial
time. Reflect the unit Gaussian to cancel the linear Taylor terms before
estimating the difference of the two dilation scales. -/

variable {g : Field} {s t : ℝ}

private theorem rescale_density (hs : 0 < s) (z : Plane) :
    s * heatDensity s (Real.sqrt s • z) = heatDensity 1 z := by
  have hq : radius (Real.sqrt s • z) ^ 2 = s * radius z ^ 2 := by
    simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt hs.le, mul_add]
  unfold heatDensity
  rw [hq, show -(s * radius z ^ 2) / (4 * s) = -(radius z ^ 2) / (4 * 1) by field_simp]
  field_simp

private theorem density_neg (z : Plane) : heatDensity 1 (-z) = heatDensity 1 z := by
  simp [heatDensity, radius]

private theorem heat_minus (hs : 0 ≤ s) (g : Field) (y : Plane) :
    heat g s y = ∫ z : Plane, heatDensity 1 z • g (y - Real.sqrt s • z) := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simp [integral_smul_const, integral_heatDensity one_pos]
  rw [heat_eq_average h, integral_heatMeasure h]
  let F := fun z => heatDensity s z • g (y - z)
  have hj := Measure.integral_comp_smul_of_nonneg volume F (Real.sqrt s)
    (hR := Real.sqrt_nonneg s)
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane, Module.finrank_prod],
    Real.sq_sqrt h.le] at hj
  change (∫ z, F z) = _
  rw [← smul_inv_smul₀ h.ne' (∫ z, F z), ← hj, ← integral_smul]
  simp_rw [F, smul_smul, rescale_density h]

private theorem heat_plus (hs : 0 ≤ s) (g : Field) (y : Plane) :
    heat g s y = ∫ z : Plane, heatDensity 1 z • g (y + Real.sqrt s • z) := by
  rw [heat_minus hs, ← integral_neg_eq_self
    (fun z : Plane => heatDensity 1 z • g (y - Real.sqrt s • z)) volume]
  simp_rw [density_neg, smul_neg, sub_neg_eq_add]

private theorem int_density (hs : 0 < s) : Integrable (heatDensity s) := by
  exact Integrable.of_integral_ne_zero (by rw [integral_heatDensity hs]; exact one_ne_zero)

def symmetricPair (g : Field) (y : Plane) (s : ℝ) (z : Plane) : Vec :=
  g (y + Real.sqrt s • z) + g (y - Real.sqrt s • z)

private theorem heat_pair (hg : SmoothTest {0}ᶜ g) (hs : 0 ≤ s) (y : Plane) :
    Integrable (fun z => heatDensity 1 z • symmetricPair g y s z) ∧
    (∫ z, heatDensity 1 z • symmetricPair g y s z) = heat g s y + heat g s y := by
  obtain ⟨C, hC⟩ := hg.2.1.exists_bound_of_continuous hg.1.continuous
  have hi (d : Plane → Plane) (hd : Continuous d) :
      Integrable (fun z => heatDensity 1 z • g (d z)) :=
    (int_density one_pos).smul_bdd C (hg.1.continuous.comp hd).aestronglyMeasurable
      (ae_of_all _ fun _ => hC _)
  have hp := hi (fun z => y + Real.sqrt s • z) (by fun_prop)
  have hn := hi (fun z => y - Real.sqrt s • z) (by fun_prop)
  simp only [symmetricPair, smul_add]
  exact ⟨hp.add hn, by rw [integral_add hp hn, ← heat_plus hs, ← heat_minus hs]⟩

private theorem sqrt_dist (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (Real.sqrt s + Real.sqrt t) * |Real.sqrt s - Real.sqrt t| = dist s t := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt s + Real.sqrt t),
    ← abs_mul, ← sq_sub_sq, Real.sq_sqrt hs, Real.sq_sqrt ht, Real.dist_eq]

private theorem taylor_diff (hg : Differentiable ℝ g) {L : ℝ≥0}
    (hl : LipschitzWith L (fderiv ℝ g)) (hs : 0 ≤ s) (ht : 0 ≤ t) (y z : Plane) :
    ‖g (y + Real.sqrt s • z) - g (y + Real.sqrt t • z) -
      fderiv ℝ g y ((Real.sqrt s - Real.sqrt t) • z)‖ ≤
        L * dist s t * ‖z‖ ^ 2 := by
  let R := (Real.sqrt s + Real.sqrt t) * ‖z‖
  have hmem (b : ℝ) (hb : 0 ≤ b) (hle : b ≤ Real.sqrt s + Real.sqrt t) :
      y + b • z ∈ Metric.closedBall y R := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hd (x : Plane) (hx : x ∈ Metric.closedBall y R) :
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * R := by
    rw [← dist_eq_norm]
    exact (hl.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hx L.coe_nonneg)
  have h := (convex_closedBall y R).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hg x) hd
    (hmem _ (Real.sqrt_nonneg t) (le_add_of_nonneg_left (Real.sqrt_nonneg s)))
    (hmem _ (Real.sqrt_nonneg s) (le_add_of_nonneg_right (Real.sqrt_nonneg t)))
  rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  rw [← sqrt_dist hs ht]
  unfold R
  ring

theorem symmetricPair_sub_le (hg : Differentiable ℝ g) {L : ℝ≥0}
    (hl : LipschitzWith L (fderiv ℝ g)) (hs : 0 ≤ s) (ht : 0 ≤ t) (y z : Plane) :
    ‖symmetricPair g y s z - symmetricPair g y t z‖ ≤
      2 * L * dist s t * ‖z‖ ^ 2 := by
  have hp := taylor_diff hg hl hs ht y z
  have hn := taylor_diff hg hl hs ht y (-z)
  simp only [smul_neg, ← sub_eq_add_neg, map_neg, norm_neg] at hn
  have h := (norm_add_le ..).trans (add_le_add hp hn)
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  congr 1
  unfold symmetricPair
  abel

/-- Absorb the second moment in a wider Gaussian of known mass. -/
theorem density_moment (z : Plane) :
    heatDensity 1 z * ‖z‖ ^ 2 ≤ 16 * heatDensity 2 z := by
  let q := radius z ^ 2
  have he : q ≤ 8 * Real.exp (q / 8) := by
    linarith [Real.add_one_le_exp (q / 8)]
  have hp : q * Real.exp (-q / 4) ≤ 8 * Real.exp (-q / 8) := by
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos (-q / 4)).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, show q / 8 + -q / 4 = -q / 8 by ring]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_radius z) 2)
    (heatDensity_nonneg one_pos z)).trans ?_
  change Real.exp (-q / (4 * 1)) / (4 * Real.pi * 1) * q ≤
    16 * (Real.exp (-q / (4 * 2)) / (4 * Real.pi * 2))
  norm_num
  field_simp
  simp only [neg_div] at hp
  linarith only [hp]

/-- Uniform time bound through the initial endpoint. A time derivative of
the heat kernel at zero is never evaluated. -/
theorem heat_time_le (hg : SmoothTest {0}ᶜ g) {L : ℝ≥0}
    (hl : LipschitzWith L (fderiv ℝ g)) (hs : 0 ≤ s) (ht : 0 ≤ t) (y : Plane) :
    ‖heat g s y - heat g t y‖ ≤ 16 * L * dist s t := by
  obtain ⟨his, hs'⟩ := heat_pair hg hs y
  obtain ⟨hit, ht'⟩ := heat_pair hg ht y
  let C := 32 * (L : ℝ) * dist s t
  have hb : ∀ z, ‖heatDensity 1 z • symmetricPair g y s z -
      heatDensity 1 z • symmetricPair g y t z‖ ≤ C * heatDensity 2 z := by
    intro z
    have h1 := heatDensity_nonneg one_pos z
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg h1]
    refine (mul_le_mul_of_nonneg_left
      (symmetricPair_sub_le (hg.1.differentiable (by simp)) hl hs ht y z) h1).trans ?_
    calc
      _ = (2 * L * dist s t) * (heatDensity 1 z * ‖z‖ ^ 2) := by ring
      _ ≤ (2 * L * dist s t) * (16 * heatDensity 2 z) :=
        mul_le_mul_of_nonneg_left (density_moment z) (by positivity)
      _ = _ := by unfold C; ring
  have hi := norm_integral_le_of_norm_le ((int_density (by norm_num : (0 : ℝ) < 2)).const_mul C)
    (ae_of_all _ hb)
  rw [integral_sub his hit, hs', ht', integral_const_mul,
    integral_heatDensity (by norm_num : (0 : ℝ) < 2), mul_one, add_sub_add_comm,
    ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hi
  unfold C at hi
  linarith

theorem gaussianFacts : GaussianFacts := by
  intro g hg hd
  refine ⟨fun _ hs => heat_smooth hg hs, fun _ hs => heat_div hg hd hs,
    (heat_joint hg).of_le (by simp), ?_⟩
  obtain ⟨C, hC, hval, hgrad⟩ := heat_bound hg
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hg.2.1.fderiv ℝ)
    (hg.1.fderiv_right (m := ∞) (by simp)) (by simp)
  refine ⟨max C (16 * L), hC.trans (le_max_left ..),
    fun s hs y => le_max_of_le_left (hval s hs y),
    fun s hs y => le_max_of_le_left (hgrad s hs y), ?_⟩
  exact fun _ hs _ ht y => (heat_time_le hg hL hs ht y).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

/-- The stream functions exist for the actual drifted Gaussian. -/
theorem freeStreams : FreeStreams := freeStreams_of_gaussian gaussianFacts

/-- Explicit masks and free streams supply all local cutoff estimates. -/
theorem freeCutoffs : Cutoffs := cutoffs freeStreams

/-- Uniform L² convergence using only the spatial capacity calculation and
the exterior forced energy inequality beyond the geometry of the body. -/
theorem direct_L2 {K : Set Plane} {T : Evolution} {k : ℝ} (hK : Body K)
    (hm : SmallMass) (he : ExteriorEnergy K T) (hg : SmoothTest {0}ᶜ g)
    (hd : ∀ y, divV g y = 0) (hk : 0 < k) :
    Tendsto (fun a => ⨆ h, ⨆ _ : MeasurableSpeed h, ⨆ t : ℝ, ⨆ τ ∈ Icc 0 k,
      eLpNorm (adjointExt K T a h t τ g - freeAdjoint h t τ g) 2 volume)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_L2 hK hm freeCutoffs he hg hd hk

/-- Lemma 3 without subsequences, with the free solution and cutoff estimates proved. -/
theorem direct_vanishingBody {K : Set Plane} {T : Evolution} (hK : Body K)
    (hw : Window K T) (hd : Adjoint.Diagonal K T) (hm : SmallMass)
    (he : ExteriorEnergy K T) : VanishingBody K T :=
  vanishingBody hK hw hd hm freeCutoffs he

/-- The spatial integral estimate and the forced energy inequality give a
uniform comparison with the unmodified free flow, including lag zero. -/
theorem uniform_L2_of_energy {K : Set Plane} {T : Evolution} {k : ℝ} (hK : Body K)
    (he : ExteriorEnergy K T) (hg : SmoothTest {0}ᶜ g) (hd : ∀ y, divV g y = 0)
    (hk : 0 < k) :
    Tendsto (fun a => ⨆ h, ⨆ _ : MeasurableSpeed h, ⨆ t : ℝ, ⨆ τ ∈ Icc 0 k,
      eLpNorm (adjointExt K T a h t τ g - freeAdjoint h t τ g) 2 volume)
      (𝓝[>] 0) (𝓝 0) :=
  direct_L2 hK Finn.SmallMass.smallMass he hg hd hk

/-- Lemma 3 from the standard window, diagonal and forced energy inputs. -/
theorem vanishingBody_of_energy {K : Set Plane} {T : Evolution} (hK : Body K)
    (hw : Window K T) (hd : Adjoint.Diagonal K T) (he : ExteriorEnergy K T) :
    VanishingBody K T :=
  direct_vanishingBody hK hw hd Finn.SmallMass.smallMass he

end Finn.Capacity
