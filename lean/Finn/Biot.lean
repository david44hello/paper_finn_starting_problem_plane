-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationBiot
public import Finn.Minkowski

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Biot
open Vorticity FarSource Finn.Representation

/-! Spatial Biot–Savart correction in Lemmas 5 and 9. The kernel on a
bounded disk is in L¹ and L³ᐟ². Cancellation at infinity supplies two
powers of decay for the same integral. -/

variable {f : Scalar} {p M : ℝ≥0∞} {y : Plane}

theorem measurable_rotInv : Measurable rotInv := by
  have hr : ContDiff ℝ ∞ (fun x : Plane => (!₂[-x.2, x.1] : Vec)) := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (show Measurable fun x : Plane => (radius x ^ 2)⁻¹ by unfold radius; fun_prop).smul
    hr.continuous.measurable

theorem biot_congr {g : Scalar} (h : f =ᵐ[volume] g) : biot f = biot g := by
  funext x
  unfold biot
  congr 1
  exact integral_congr_ae (h.mono fun z hz => congrArg (· • rotInv (x-z)) hz)

theorem measurable (hf : AEStronglyMeasurable f volume) : Measurable (biot f) := by
  rw [biot_congr hf.ae_eq_mk]
  have hm : Measurable (fun w : Plane × Plane => hf.mk f w.2 • rotInv (w.1 - w.2)) :=
    (hf.stronglyMeasurable_mk.measurable.comp measurable_snd).smul
      (measurable_rotInv.comp (measurable_fst.sub measurable_snd))
  exact (measurable_const (a := (2 * Real.pi)⁻¹)).smul
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem far_meas : MeasurableSet far :=
  measurableSet_le measurable_const (by unfold radius; fun_prop)

theorem disk_meas (R : ℝ) : MeasurableSet (disk R) :=
  measurableSet_lt (by unfold radius; fun_prop) measurable_const

/-- Polar integration for the powers of the two kernel bounds. -/
private theorem radial_mem {E : Type} [NormedAddCommGroup E] {u : Plane → E}
    (hu : AEStronglyMeasurable u volume) (hp : 0 < p) (ht : p < ⊤) {g : ℝ → ℝ}
    (hm : Measurable g) (hi : Integrable g)
    (he : ∀ x : Plane, 0 < radius x → radius x * ‖u x‖ ^ p.toReal = g (radius x)) :
    MemLp u p volume := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp.ne' ht.ne hu,
    ← lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ t in polarCoord.target, ‖g t.1‖ₑ := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun t h => ?_
      have heq : radius (polarCoord.symm t) = t.1 := congrArg Prod.fst (polarCoord.right_inv h)
      have hr : 0 < t.1 := h.1
      rw [smul_eq_mul, ← heq, ← he _ (heq.symm ▸ hr), Real.eNorm_of_nonneg
        (mul_nonneg (heq.symm ▸ hr.le) (Real.rpow_nonneg (norm_nonneg _) _)),
        ENNReal.ofReal_mul (heq.symm ▸ hr.le), ← ENNReal.ofReal_rpow_of_nonneg
          (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]
    _ < ⊤ := by
      rw [polarCoord_target, Measure.volume_eq_prod,
        setLIntegral_prod_symm (fun t : Plane => ‖g t.1‖ₑ)
          (hm.comp measurable_fst).eNorm.aemeasurable]
      simp only [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top (hi.restrict (s := Ioi 0)).hasFiniteIntegral
        ENNReal.ofReal_lt_top

def localKernel (R : ℝ) : Field := (disk R).indicator rotInv

theorem local_mem {R : ℝ} (hr : 0 < R) (hp : 0 < p) (ht : p < ⊤)
    (hp' : p.toReal < 2) : MemLp (localKernel R) p volume := by
  refine radial_mem (measurable_rotInv.indicator (disk_meas R)).aestronglyMeasurable hp ht
    (g := (Ioo 0 R).indicator (fun r => r ^ (1 - p.toReal)))
    (Measurable.indicator (by fun_prop) measurableSet_Ioo)
    (((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr (by linarith)).integrable_indicator
      measurableSet_Ioo) ?_
  intro x hx
  by_cases h : radius x < R
  · rw [localKernel, indicator_of_mem (show x ∈ disk R from h), norm_rotInv,
      indicator_of_mem (show radius x ∈ Ioo 0 R from ⟨hx,h⟩), Real.inv_rpow hx.le,
      Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
  · simp [localKernel, disk, indicator, h, Real.zero_rpow
        (ENNReal.toReal_pos hp.ne' ht.ne).ne']

def tail (x : Plane) : ℝ := (radius x ^ 2)⁻¹

theorem tail_mem (hp : 1 < p) (ht : p < ⊤) : MemLp tail p (dx far) := by
  have hpos : 0 < p := zero_lt_one.trans hp
  have h1 : 1 < p.toReal := by
    simpa using ENNReal.toReal_strict_mono ht.ne hp
  have hm : Measurable tail := by unfold tail radius; fun_prop
  suffices h : MemLp (far.indicator tail) p volume by
    rw [memLp_iff_eLpNorm_of_ne_zero hpos.ne', dx,
      ← eLpNorm_indicator_eq_eLpNorm_restrict far_meas.nullMeasurableSet]
    exact h.eLpNorm_lt_top
  refine radial_mem (hm.indicator far_meas).aestronglyMeasurable hpos ht
    (g := (Ici 2).indicator (fun r => r ^ (1 - 2 * p.toReal)))
    (Measurable.indicator (by fun_prop) measurableSet_Ici) ?_ ?_
  · apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  intro x hx
  by_cases h : 2 ≤ radius x
  · rw [indicator_of_mem (show x ∈ far from h), tail, Real.norm_of_nonneg (by positivity),
      indicator_of_mem (show radius x ∈ Ici 2 from h), Real.inv_rpow (by positivity),
      Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv, Real.rpow_mul hx.le, Real.rpow_two]
  · simp [indicator, far, h, Real.zero_rpow (ENNReal.toReal_pos hpos.ne' ht.ne).ne']

theorem local_integrable {R : ℝ} (hr : 0 < R) : Integrable (localKernel R) :=
  memLp_one_iff_integrable.mp (local_mem hr zero_lt_one (by norm_num) (by norm_num))

theorem truncate {R : ℝ} (hy : radius y < R) (hs : tsupport f ⊆ annulus) :
    (fun z => f z • rotInv (y-z)) = fun z => f z • localKernel (R+2) (y-z) := by
  funext z
  by_cases hz : f z = 0
  · simp [hz]
  have hz' : radius z < 3/2 := (hs (subset_tsupport _ hz)).2
  have hneg : radius (-z) = radius z := by simp [radius]
  have h : y-z ∈ disk (R+2) := by
    change radius (y-z) < R+2
    rw [sub_eq_add_neg]
    linarith [Annulus.radius_triangle y (-z)]
  rw [localKernel, indicator_of_mem h]

theorem integrable_far (hy : y ∈ far) (hs : tsupport f ⊆ annulus) (hf : Integrable f) :
    Integrable (fun z => f z • rotInv (y-z)) := by
  apply (hf.norm.mul_const 2).mono' (hf.aestronglyMeasurable.smul
    (measurable_rotInv.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  refine ae_of_all _ fun z => ?_
  by_cases hz : f z = 0
  · simp [hz]
  have hb : 1/2 ≤ radius (y-z) := (annulus_separated hy (hs (subset_tsupport _ hz))).2
  change ‖f z • rotInv (y-z)‖ ≤ ‖f z‖ * 2
  rw [norm_smul, norm_rotInv]
  exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hb).trans
    (by norm_num)) (norm_nonneg _)

/-- The actual Bochner integral exists almost everywhere for L¹ annular data. -/
theorem integrable_ae (hs : tsupport f ⊆ annulus) (hf : Integrable f) :
    ∀ᵐ y : Plane, Integrable (fun z => f z • rotInv (y-z)) := by
  have h := hf.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
    (local_integrable (by norm_num : (0:ℝ) < 2+2))
  filter_upwards [h.prod_right_ae] with y hy
  rcases lt_or_ge (radius y) 2 with h | h
  · rw [truncate h hs]
    exact hy
  exact integrable_far h hs hf

theorem local_three_halves : MemLp (localKernel (2+2)) (3/2) volume :=
  local_mem (by norm_num) (by norm_num) (by finiteness) (by norm_num)

private theorem local_holder (y : Plane) (hf : Bound 3 f M) :
    eLpNorm (fun z => f z • localKernel (2+2) (y-z)) 1 volume ≤
      eLpNorm (localKernel (2+2)) (3/2) volume * M := by
  have : ENNReal.HolderTriple 3 (3/2) 1 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 3) (q := 3/2)
    (φ := f) (f := localKernel (2+2) ∘ (y - ·)) (μ := volume) zero_lt_one).trans ?_
  rw [eLpNorm_comp_measurePreserving local_three_halves.aestronglyMeasurable
    (volume.measurePreserving_sub_left y), mul_comm]
  exact mul_le_mul_right hf.le _

/-- For L³ data the singularity is integrable even at every observation point. -/
theorem integrable (y : Plane) (hf : Bound 3 f M) :
    Integrable (fun z => f z • rotInv (y-z)) := by
  rcases lt_or_ge (radius y) 2 with h | h
  · rw [truncate h hf.support, ← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_pos zero_lt_one]
    exact (local_holder y (M := eLpNorm f 3 volume) ⟨hf.support, hf.mem, le_rfl⟩).trans_lt
      (ENNReal.mul_lt_top local_three_halves.eLpNorm_lt_top hf.mem.eLpNorm_lt_top)
  exact biot_integrable h hf

private theorem normalization : ‖(2 * Real.pi)⁻¹‖ₑ ≤ 1 := by
  rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_le_one]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

/-- Mean subtraction for integrable data, including the L² case. -/
theorem far_le (hy : y ∈ far) (hs : tsupport f ⊆ annulus) (hz : ZeroIntegral f) :
    ‖biot f y‖ₑ ≤ localized f y := by
  have hc : biot f y = (2 * Real.pi)⁻¹ • ∫ z, f z • (rotInv (y-z) - rotInv y) := by
    simp_rw [smul_sub]
    rw [integral_sub (integrable_far hy hs hz.1) (hz.1.smul_const _),
      integral_smul_const, hz.2, zero_smul, sub_zero]
    rfl
  rw [hc, eNorm_smul]
  refine (mul_le_of_le_one_left' normalization).trans
    ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_))
  by_cases he : f z = 0
  · simp [he]
  have hd : 1/2 ≤ radius (y-z) := (annulus_separated hy (hs (subset_tsupport _ he))).2
  change 2 ≤ radius y at hy
  rw [eNorm_smul, mul_comm, ← ofReal_norm, norm_sub_rotInv (by linarith) (by linarith),
    sub_sub_cancel]

theorem radial_two (hy : y ∈ far) (hf : Bound 2 f M) (hz : ZeroIntegral f) :
    ‖biot f y‖ₑ ≤ 6 * (factor 1 2 * M) * ENNReal.ofReal ((radius y ^ 2)⁻¹) := by
  refine (far_le hy hf.support hz).trans ?_
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_right (hf.mass (by norm_num)) _)
  rw [← lintegral_const_mul'' _ hf.mem.aestronglyMeasurable.eNorm]
  apply lintegral_mono
  intro z
  by_cases he : f z = 0
  · simp [he]
  refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal (radial_bound hy
    (hf.support (subset_tsupport _ he)))).trans_eq ?_) _
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The L¹ × L² case of Young's inequality, obtained by translating
the second factor in the integral Minkowski inequality. -/
private theorem young_two (k : Field) (g : Scalar) (hk : Measurable k) (hg : Measurable g) :
    (∫⁻ y, (∫⁻ x, ‖k x‖ₑ * ‖g (y-x)‖ₑ) ^ 2) ^ (1/2 : ℝ) ≤
      eLpNorm k 1 volume * eLpNorm g 2 volume := by
  refine (Minkowski.integral_le volume volume (fun x y : Plane => ‖k x‖ₑ * ‖g (y-x)‖ₑ)
    ((hk.comp measurable_fst).eNorm.mul
      (hg.comp (measurable_snd.sub measurable_fst)).eNorm)).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable,
    ← lintegral_mul_const _ hk.eNorm]
  refine lintegral_mono fun x => le_of_eq ?_
  simp only [mul_pow]
  have hm : Measurable (fun y => ‖g (y-x)‖ₑ ^ 2) :=
    (hg.comp (measurable_id.sub measurable_const)).eNorm.pow_const _
  rw [lintegral_const_mul _ hm, lintegral_sub_right_eq_self (fun z => ‖g z‖ₑ ^ 2) x,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_two, one_div, ENNReal.rpow_rpow_inv (by norm_num),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]

private theorem near_le (hy : y ∈ farᶜ) (hs : tsupport f ⊆ annulus) :
    ‖biot f y‖ₑ ≤ ∫⁻ z, ‖f z • localKernel (2+2) (y-z)‖ₑ := by
  rw [biot, truncate (show radius y < 2 from lt_of_not_ge hy) hs, eNorm_smul]
  exact (mul_le_of_le_one_left' normalization).trans (eNorm_integral_le_lintegral_eNorm _)

theorem near_two (hf : Bound 2 f M) :
    eLpNorm (biot f) 2 (dx farᶜ) ≤ eLpNorm (localKernel (2+2)) 1 volume * M := by
  have ha := hf.mem.aestronglyMeasurable
  let g := ha.mk f
  have hg : Measurable g := ha.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[volume] g := ha.ae_eq_mk
  have hk := measurable_rotInv.indicator (disk_meas (2+2))
  refine le_trans ?_ ((young_two (localKernel (2+2)) g hk hg).trans
    (mul_le_mul_right ((eLpNorm_congr_ae hfg.symm).le.trans hf.le) _))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num)
    (measurable ha).aestronglyMeasurable, ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine le_trans ?_ (setLIntegral_le_lintegral farᶜ _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem far_meas.compl] with y hy
  rw [ENNReal.rpow_two]
  refine pow_le_pow_left₀ bot_le ((near_le hy hf.support).trans ?_) _
  rw [← lintegral_sub_left_eq_self
    (fun x => ‖localKernel (2+2) x‖ₑ * ‖g (y-x)‖ₑ) y]
  apply lintegral_mono_ae
  filter_upwards [hfg] with z hz
  rw [eNorm_smul, sub_sub_cancel, hz, mul_comm]

theorem near_four (hf : Bound 3 f M) :
    eLpNorm (biot f) 4 (dx farᶜ) ≤
      (eLpNorm (localKernel (2+2)) (3/2) volume * M) * volume farᶜ ^ (1/4 : ℝ) := by
  have h : ∀ᵐ y ∂dx farᶜ, ‖biot f y‖ₑ ≤ eLpNorm (localKernel (2+2)) (3/2) volume * M := by
    filter_upwards [ae_restrict_mem far_meas.compl] with y hy
    exact (near_le hy hf.support).trans
      (lintegral_eNorm_le_eLpNorm_one.trans (local_holder y hf))
  simpa only [dx, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div, smul_eq_mul]
    using eLpNorm_le_of_ae_eNorm_bound (p := 4)
      (measurable hf.mem.aestronglyMeasurable).aestronglyMeasurable h

private theorem split_le (hf : AEStronglyMeasurable f volume) (hp : 1 ≤ p)
    {A B : ℝ≥0∞} (ha : eLpNorm (biot f) p (dx farᶜ) ≤ A * M)
    (hb : ∀ y ∈ far, ‖biot f y‖ₑ ≤ B * M * ENNReal.ofReal ((radius y ^ 2)⁻¹)) :
    eLpNorm (biot f) p volume ≤ (A + B * eLpNorm tail p (dx far)) * M := by
  have h := eLpNorm_add_le (f := farᶜ.indicator (biot f)) (g := far.indicator (biot f))
    (μ := volume) hp
  rw [add_comm, indicator_self_add_compl,
    eLpNorm_indicator_eq_eLpNorm_restrict far_meas.compl.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict far_meas.nullMeasurableSet] at h
  rw [add_mul, mul_right_comm B]
  refine h.trans (add_le_add ha (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (measurable hf).aestronglyMeasurable ?_))
  filter_upwards [ae_restrict_mem far_meas] with y hy
  rw [Real.eNorm_of_nonneg (show 0 ≤ tail y by unfold tail; positivity)]
  exact hb y hy

/-- Operator norms bounded using only fixed spatial kernels and annulus measure. -/
def C2 : ℝ≥0∞ := eLpNorm (localKernel (2+2)) 1 volume +
  6 * factor 1 2 * eLpNorm tail 2 (dx far)

def C4 : ℝ≥0∞ := eLpNorm (localKernel (2+2)) (3/2) volume * volume farᶜ ^ (1/4 : ℝ) +
  6 * factor 1 3 * eLpNorm tail 4 (dx far)

theorem C2_lt : C2 < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨(local_mem (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).eLpNorm_lt_top,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
      (factor_lt le_rfl (by norm_num) (by norm_num)))
      (tail_mem (by norm_num) (by norm_num)).eLpNorm_lt_top⟩

theorem C4_lt : C4 < ⊤ := by
  have h : volume farᶜ < ⊤ :=
    (measure_mono (show farᶜ ⊆ Geometry.closedDisk 2 from fun y hx =>
      (show radius y < 2 from lt_of_not_ge hx).le)).trans_lt
        (Geometry.isCompact_closedDisk _).measure_lt_top
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top local_three_halves.eLpNorm_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
      (factor_lt le_rfl (by norm_num) (by norm_num)))
      (tail_mem (by norm_num) (by norm_num)).eLpNorm_lt_top⟩

theorem l2 (hf : Bound 2 f M) (hz : ZeroIntegral f) :
    eLpNorm (biot f) 2 volume ≤ C2 * M := by
  refine split_le hf.mem.aestronglyMeasurable (by norm_num) (near_two hf) ?_
  intro y hy
  rw [mul_assoc 6]
  exact radial_two hy hf hz

theorem l4 (hf : Bound 3 f M) (hz : ZeroIntegral f) :
    eLpNorm (biot f) 4 volume ≤ C4 * M := by
  refine split_le hf.mem.aestronglyMeasurable (by norm_num) ?_ ?_
  · rw [mul_right_comm]
    exact near_four hf
  intro y hy
  rw [mul_assoc 6]
  exact biot_radial hy hf hz

theorem mem_two (hf : Bound 2 f M) (hz : ZeroIntegral f) : MemLp (biot f) 2 volume :=
  (memLp_iff_eLpNorm_of_pos zero_lt_two).mpr
    ((l2 (M := eLpNorm f 2 volume) ⟨hf.support, hf.mem, le_rfl⟩ hz).trans_lt
      (ENNReal.mul_lt_top C2_lt hf.mem.eLpNorm_lt_top))

theorem mem_four (hf : Bound 3 f M) (hz : ZeroIntegral f) : MemLp (biot f) 4 volume :=
  (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 4)).mpr
    ((l4 (M := eLpNorm f 3 volume) ⟨hf.support, hf.mem, le_rfl⟩ hz).trans_lt
      (ENNReal.mul_lt_top C4_lt hf.mem.eLpNorm_lt_top))

end Finn.Biot
