-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Disc
public import Finn.WakeMass
import Finn.Far

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Finn.DiscBounds

/-! ## Lemma 9. From the decomposition to the two far-field estimates -/

/-- The localized terms V₀ and V₁ have time norm bounded by H. The free
potential V₂ has time norm bounded by J, with the weighted estimate of
Lemma 8. The same constant works for every admissible energy datum. -/
def Decomposition (K : Set Plane) (C : ℝ) : Prop :=
  ∀ P : EnergyData, P.Valid K →
    let Ω := exterior K P.a
    let L := localMass Ω P.z P.T
    let I := inputMass Ω P.z₀ P.f P.T
    ∃ H J : Plane → ℝ≥0∞, AEMeasurable H (dx far) ∧ AEMeasurable J (dx far) ∧
      (∀ᵐ y ∂dx far, eLpNorm (fun t => P.z t y) 2 (volume.restrict (Ioo 0 P.T)) ≤
        H y + J y) ∧
      (∀ᵐ y ∂dx far, H y ≤ ENNReal.ofReal C * (L ^ (1 / 2 : ℝ) + I ^ (1 / 2 : ℝ)) /
        ENNReal.ofReal (wake y)) ∧
      (∫⁻ y in far, (J y / ENNReal.ofReal (wake y)) ^ 2) ≤ ENNReal.ofReal C * I

open Disc

/-! ### The distant disc -/

theorem measurableSet_remoteDisk (R : ℝ) : MeasurableSet (remoteDisk R) := by
  unfold remoteDisk radius
  exact measurableSet_lt (by fun_prop) measurable_const

private theorem measurableSet_far : MeasurableSet far := by
  unfold far radius
  exact measurableSet_le measurable_const (by fun_prop)

private theorem remote_coords {R : ℝ} {y : Plane} (hy : y ∈ remoteDisk R) :
    |y.1| ≤ 1 ∧ R - 1 ≤ y.2 ∧ y.2 ≤ R + 1 := by
  have h₁ : |(y - (0, R)).1| ≤ radius (y - (0, R)) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : |(y - (0, R)).2| ≤ radius (y - (0, R)) :=
    Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  change radius (y - (0, R)) < 1 at hy
  obtain ⟨hl, hu⟩ : -1 ≤ y.2 - R ∧ y.2 - R ≤ 1 := abs_le.mp (h₂.trans hy.le)
  exact ⟨by simpa using h₁.trans hy.le, by linarith, by linarith⟩

theorem remoteDisk_subset_far {R : ℝ} (hR : 4 ≤ R) : remoteDisk R ⊆ far := by
  intro y hy
  have h₂ : |y.2| ≤ radius y := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact (show 2 ≤ y.2 by linarith [(remote_coords hy).2.1]).trans
    ((le_abs_self _).trans h₂)

theorem remoteDisk_subset_exterior {K : Set Plane} (hK : Body K)
    {a R : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hR : 4 ≤ R) :
    remoteDisk R ⊆ exterior K a :=
  (remoteDisk_subset_far hR).trans (Far.far_subset_exterior hK ha)

theorem wake_remoteDisk {R : ℝ} (hR : 4 ≤ R) {y : Plane} (hy : y ∈ remoteDisk R) :
    R / 2 ≤ wake y ∧ wake y ≤ 2 * R := by
  obtain ⟨hx, hl, hu⟩ := remote_coords hy
  have hx' : Real.sqrt |y.1| ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by simpa using hx)
  rw [wake, abs_of_nonneg (show 0 ≤ y.2 by linarith)]
  constructor <;> linarith [Real.sqrt_nonneg |y.1|]

theorem volume_remoteDisk_le (R : ℝ) : volume (remoteDisk R) ≤ 4 := by
  calc
    _ ≤ volume (Icc (-1 : ℝ) 1 ×ˢ Icc (R - 1) (R + 1)) := by
      apply measure_mono
      intro y hy
      exact ⟨abs_le.mp (remote_coords hy).1, (remote_coords hy).2⟩
    _ = 4 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        show R + 1 - (R - 1) = 2 by ring]
      norm_num

/-! ### Interchanging space and time inside the fluid -/

/-- The time L² norm at a fixed spatial point. -/
def timeNorm (z : Flow) (T : ℝ) (y : Plane) : ℝ≥0∞ :=
  eLpNorm (fun t => z t y) 2 (volume.restrict (Ioo 0 T))

private theorem timeNorm_sq {z : Flow} {T : ℝ} {y : Plane}
    (hm : AEStronglyMeasurable (fun t => z t y) (volume.restrict (Ioo 0 T))) :
    timeNorm z T y ^ 2 = ∫⁻ t in Ioo 0 T, ENNReal.ofReal (‖z t y‖ ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hm
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  unfold timeNorm
  rw [h]
  exact lintegral_congr fun t => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {Ω s : Set Plane} {z : Flow} {T R : ℝ}

/-- Tonelli used only on the product with s. In particular, the values of
the chosen representative of z inside the obstacle never enter the proof. -/
theorem weighted_mass_eq (hz : EnergyClass Ω z T) (hs : s ⊆ Ω)
    {w : Plane → ℝ} (hw : Measurable w) :
    (∫⁻ t in Ioo 0 T, ∫⁻ y in s, ENNReal.ofReal (w y * ‖z t y‖ ^ 2)) =
      ∫⁻ y in s, ENNReal.ofReal (w y) * timeNorm z T y ^ 2 := by
  have hm : AEStronglyMeasurable (Function.uncurry z)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict s)) := by
    have : SFinite (dx Ω) := by unfold dx; infer_instance
    exact hz.1.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono_set volume hs))
  have hF : AEMeasurable
      (Function.uncurry fun t y => ENNReal.ofReal (w y * ‖z t y‖ ^ 2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict s)) :=
    ((hw.comp measurable_snd).aemeasurable.mul
      (hm.norm.aemeasurable.pow_const (2 : ℕ))).ennreal_ofReal
  rw [lintegral_lintegral_swap hF]
  apply lintegral_congr_ae
  filter_upwards [hm.prodMk_right] with y hy
  rw [timeNorm_sq hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun t => ENNReal.ofReal_mul' (sq_nonneg _)

theorem wakeMass_eq (hz : EnergyClass Ω z T) (hs : far ⊆ Ω) :
    wakeMass z T = ∫⁻ y in far, (timeNorm z T y / ENNReal.ofReal (wake y)) ^ 2 := by
  have hw : Measurable (fun y => (wake y ^ 2)⁻¹) := by unfold wake; fun_prop
  rw [wakeMass, weighted_mass_eq hz hs hw]
  refine setLIntegral_congr_fun measurableSet_far fun y hy => ?_
  have h : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hy)
  rw [ENNReal.ofReal_inv_of_pos (pow_pos h 2), ENNReal.ofReal_pow h.le, ENNReal.inv_pow,
    div_eq_mul_inv, mul_pow, mul_comm]

theorem remoteMass_eq (hz : EnergyClass Ω z T) (hs : remoteDisk R ⊆ Ω) :
    remoteMass Ω z T R = ∫⁻ y in remoteDisk R, timeNorm z T y ^ 2 := by
  calc
    _ = ∫⁻ t in Ioo 0 T, ∫⁻ y in remoteDisk R, ENNReal.ofReal (‖z t y‖ ^ 2) := by
      refine lintegral_congr fun t => setLIntegral_congr_fun (measurableSet_remoteDisk R)
        fun y hy => ?_
      rw [indicator_of_mem (hs hy)]
    _ = _ := by simpa using weighted_mass_eq hz hs (measurable_const (a := (1 : ℝ)))

/-! ### L² estimates for the majorants -/

variable {H J : Plane → ℝ≥0∞} {C : ℝ} {M I : ℝ≥0∞}

private theorem norm_le_add {f : Plane → ℝ≥0∞}
    (hH : AEMeasurable H (dx s)) (hJ : AEMeasurable J (dx s))
    (hf : ∀ᵐ y ∂dx s, f y ≤ H y + J y) :
    (∫⁻ y in s, f y ^ 2) ^ (1 / 2 : ℝ) ≤
      (∫⁻ y in s, H y ^ 2) ^ (1 / 2 : ℝ) + (∫⁻ y in s, J y ^ 2) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_Lp_add_le hH hJ (by norm_num : (1 : ℝ) ≤ 2)
  simp only [Pi.add_apply, ENNReal.rpow_two] at h
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)) h
  filter_upwards [hf] with y hy using pow_le_pow_left₀ bot_le hy 2

/-- L² domination by a scalar multiple, valid also for an infinite scalar. -/
private theorem norm_le_mul {f g : Plane → ℝ≥0∞} {A B : ℝ≥0∞}
    (hg : AEMeasurable g (dx s)) (hf : ∀ᵐ y ∂dx s, f y ≤ A * g y)
    (hB : (∫⁻ y in s, g y ^ 2) ≤ B ^ 2) :
    (∫⁻ y in s, f y ^ 2) ^ (1 / 2 : ℝ) ≤ A * B := by
  rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
    mul_pow]
  refine le_trans ?_ (mul_le_mul_right hB (A ^ 2))
  unfold dx at hg
  rw [← lintegral_const_mul'' _ (hg.pow_const (2 : ℕ))]
  apply lintegral_mono_ae
  filter_upwards [hf] with y hy
  rw [← mul_pow]
  exact pow_le_pow_left₀ bot_le hy 2

private theorem potential_sq (hC : 0 ≤ C) (I : ℝ≥0∞) :
    (ENNReal.ofReal (Real.sqrt C) * I ^ (1 / 2 : ℝ)) ^ 2 = ENNReal.ofReal C * I := by
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hC,
    one_div, ← ENNReal.rpow_two (I ^ (2 : ℝ)⁻¹), ENNReal.rpow_inv_rpow (by norm_num)]

private theorem measurable_wake : Measurable (fun y => ENNReal.ofReal (wake y)) := by
  unfold wake
  fun_prop

/-- On the far region the spatial weight and the localized decay give
two inverse powers of N before squaring. -/
theorem localized_wake_le
    (hH : ∀ᵐ y ∂dx far, H y ≤ M / ENNReal.ofReal (wake y)) :
    (∫⁻ y in far, (H y / ENNReal.ofReal (wake y)) ^ 2) ^ (1 / 2 : ℝ) ≤ M * 8 := by
  let g (y : Plane) := ENNReal.ofReal ((wake y ^ 2)⁻¹)
  have hg : Measurable g := by unfold g wake; fun_prop
  refine norm_le_mul hg.aemeasurable ?_ ?_
  · filter_upwards [hH, ae_restrict_mem (μ := volume) measurableSet_far] with y hy hfar
    have h : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hfar)
    refine (ENNReal.div_le_div_right hy _).trans_eq ?_
    unfold g
    rw [ENNReal.ofReal_inv_of_pos (pow_pos h 2), ENNReal.ofReal_pow h.le, ENNReal.inv_pow,
      div_eq_mul_inv, div_eq_mul_inv, mul_assoc, sq]
  · calc
      _ = ∫⁻ y in far, ENNReal.ofReal ((wake y ^ 4)⁻¹) := by
        refine lintegral_congr fun y => ?_
        unfold g
        rw [← ENNReal.ofReal_pow (by positivity), inv_pow, ← pow_mul]
      _ ≤ ∫⁻ y in {y | 1 ≤ wake y}, ENNReal.ofReal ((wake y ^ 4)⁻¹) :=
        lintegral_mono_set fun _ hy => Far.one_le_wake hy
      _ ≤ 8 ^ 2 := (WakeMass.lintegral_wake_inv_four_ge zero_lt_one).trans (by norm_num)

/-- N ≥ R/2 on the disc, whose area is at most four. -/
theorem localized_remote_le (hR : 4 ≤ R)
    (hH : ∀ᵐ y ∂dx far, H y ≤ ENNReal.ofReal C * M / ENNReal.ofReal (wake y)) :
    (∫⁻ y in remoteDisk R, H y ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (4 * C / R) * M := by
  have hr : 0 < R / 2 := by linarith
  rw [show 4 * C / R = C / (R / 2) * 2 by ring, ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, mul_right_comm]
  refine norm_le_mul (g := fun _ => 1) aemeasurable_const ?_ ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (μ := volume)
      (remoteDisk_subset_far hR) hH, ae_restrict_mem (μ := volume) (measurableSet_remoteDisk R)]
      with y hy hmem
    rw [mul_one, ENNReal.ofReal_div_of_pos hr, ← ENNReal.mul_div_right_comm]
    exact hy.trans (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal
      (wake_remoteDisk hR hmem).1) _)
  · rw [setLIntegral_const, one_pow, one_mul]
    exact (volume_remoteDisk_le R).trans (by norm_num)

/-- Removing the potential's weight costs at most 2R on the disc. -/
theorem potential_remote_le (hC : 0 ≤ C) (hR : 4 ≤ R) (hJ : AEMeasurable J (dx far))
    (hpot : (∫⁻ y in far, (J y / ENNReal.ofReal (wake y)) ^ 2) ≤ ENNReal.ofReal C * I) :
    (∫⁻ y in remoteDisk R, J y ^ 2) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * R * Real.sqrt C) * I ^ (1 / 2 : ℝ) := by
  have hm : dx (remoteDisk R) ≤ dx far := Measure.restrict_mono_set volume (remoteDisk_subset_far hR)
  rw [ENNReal.ofReal_mul' (Real.sqrt_nonneg _), mul_assoc]
  refine norm_le_mul ((hJ.mono_measure hm).div measurable_wake.aemeasurable) ?_ ?_
  · apply ae_restrict_of_forall_mem (μ := volume) (measurableSet_remoteDisk R)
    intro y hy
    have hw : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake (remoteDisk_subset_far hR hy))
    refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (wake_remoteDisk hR hy).2) _)
    rw [Pi.div_apply, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top]
  · rw [potential_sq hC]
    exact (lintegral_mono_set (remoteDisk_subset_far hR)).trans hpot

/-- Both estimates for one decomposition, with M bounding the input norm.
Only the far region of the fluid is used. -/
theorem mass_bounds (hz : EnergyClass Ω z T) (hs : far ⊆ Ω)
    (hC : 0 ≤ C) (hI : I ^ (1 / 2 : ℝ) ≤ M)
    (hH : AEMeasurable H (dx far)) (hJ : AEMeasurable J (dx far))
    (hslice : ∀ᵐ y ∂dx far, timeNorm z T y ≤ H y + J y)
    (hloc : ∀ᵐ y ∂dx far, H y ≤ ENNReal.ofReal C * M / ENNReal.ofReal (wake y))
    (hpot : (∫⁻ y in far, (J y / ENNReal.ofReal (wake y)) ^ 2) ≤ ENNReal.ofReal C * I) :
    wakeMass z T ≤ ENNReal.ofReal ((8 * C + Real.sqrt C) ^ 2) * M ^ 2 ∧
    ∀ R ≥ 4, remoteMass Ω z T R ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (4 * C / R) * M +
      ENNReal.ofReal (2 * R * Real.sqrt C) * I ^ (1 / 2 : ℝ) := by
  constructor
  · rw [wakeMass_eq hz hs, ENNReal.ofReal_pow (by positivity), ← mul_pow, ← ENNReal.rpow_two,
      ← ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ← one_div]
    refine (norm_le_add (hH.div measurable_wake.aemeasurable)
      (hJ.div measurable_wake.aemeasurable) ?_).trans ?_
    · filter_upwards [hslice] with y hy
      rw [Pi.div_apply, Pi.div_apply, ← ENNReal.add_div]
      exact ENNReal.div_le_div_right hy _
    rw [ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _), add_mul]
    refine add_le_add ((localized_wake_le hloc).trans_eq ?_) ?_
    · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat,
        mul_assoc 8, mul_comm]
    · refine le_trans ?_ (mul_le_mul_right hI (ENNReal.ofReal (Real.sqrt C)))
      rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
        ← one_div, potential_sq hC]
      exact hpot
  · intro R hR
    have hsub := remoteDisk_subset_far hR
    have hm : dx (remoteDisk R) ≤ dx far := Measure.restrict_mono_set volume hsub
    rw [remoteMass_eq hz (hsub.trans hs)]
    exact (norm_le_add (hH.mono_measure hm) (hJ.mono_measure hm)
      (hslice.filter_mono (ae_mono hm))).trans
      (add_le_add (localized_remote_le hR hloc) (potential_remote_le hC hR hJ hpot))

/-- Uniform estimates from the time-slice decomposition. The coefficient of
the local norm in the distant disc decays as 1/R. -/
theorem estimates {K : Set Plane} {C : ℝ}
    (hK : Body K) (hC : 0 ≤ C) (hd : Decomposition K C) :
    Disc.WakeEstimate K ((8 * C + Real.sqrt C) ^ 2) ∧
    Disc.RemoteEstimate K (4 * C) (fun R => 2 * R * Real.sqrt C) := by
  rw [WakeEstimate, RemoteEstimate, ← forall_and]
  intro P
  rw [← forall_and]
  intro hP
  obtain ⟨H, J, hmH, hmJ, hslice, hloc, hpot⟩ := hd P hP
  obtain ⟨ha, _, _, _, _, hz, _⟩ := hP
  exact mass_bounds hz (Far.far_subset_exterior hK ha) hC le_add_self hmH hmJ hslice hloc hpot

/-- With the Poincaré comparison, the decomposition gives Lemma 9. -/
theorem spaceTimeEstimate_of_decomposition {K : Set Plane} {C Cp : ℝ} {Dp : ℝ → ℝ}
    (hK : Body K) (hC : 0 ≤ C) (hd : Decomposition K C)
    (hCp : 0 ≤ Cp) (hDp : ∀ R ≥ 4, 0 ≤ Dp R)
    (hp : Disc.PoincareEstimate K Cp Dp) : SpaceTimeEstimate K := by
  obtain ⟨hw, hr⟩ := estimates hK hC hd
  refine Disc.spaceTimeEstimate_of_bounds (sq_nonneg _) (by positivity) hCp ?_ hDp hw hr hp
  intro R hR
  have : 0 ≤ R := by linarith
  exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

end Finn.DiscBounds
