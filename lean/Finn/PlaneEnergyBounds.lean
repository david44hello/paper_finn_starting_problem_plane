-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.WholeEnergy
public import Finn.WindowVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneEnergy

open Vorticity FarSource Finn.Representation KernelSpace

/-! Lemma 9. We keep the norm inside the source integrals. The resulting
positive majorant controls the velocity and permits testing against any
L² field, with all three integrations absolutely convergent. -/

def rhs (T : ℝ) (h : Speed) (w : Flow) (c : Coefficients) : Flow := fun t y =>
  EnergyVector.annularFlow h c Oseen.J t y +
    (Extension.propagated h (w 0) t y +
      potential h Oseen.divergence (WholeEnergy.clipped T c.force) t y)

def heatTest (h : Speed) (w : Flow) (t : ℝ) (g : Scalar) (z : Plane) : ℝ :=
  ∫ y, curlTerm (Adjoint.heatDensity t (y - (z + (distance h t t, 0))) • w 0 z) g y

def sourceTest (h : Speed) (c : Coefficients) (t : ℝ) (g : Scalar) (τ : ℝ) (z : Plane) : ℝ :=
  (∫ y, curlTerm (Oseen.divergence τ (y - (z + (distance h t τ, 0))) (c.force (t-τ) z)) g y) +
  (∑ i, c.first i (t-τ) z * ∫ y, curlTerm (Oseen.first i τ (y - (z + (distance h t τ, 0)))) g y) +
  (∑ i, ∑ j, c.second i j (t-τ) z *
    ∫ y, curlTerm (Oseen.second i j τ (y - (z + (distance h t τ, 0)))) g y)

section Norm

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f g : α → ℝ≥0∞}

def two (μ : Measure α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ 2 ∂μ) ^ (1/2 : ℝ)

theorem two_sq (μ : Measure α) (f : α → ℝ≥0∞) :
    two μ f ^ 2 = ∫⁻ x, f x ^ 2 ∂μ := by
  rw [two, one_div, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow (by norm_num)]

theorem two_mono (h : f ≤ᵐ[μ] g) : two μ f ≤ two μ g :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hx => pow_le_pow_left hx 2))
    (by norm_num)

theorem two_eq {E : Type*} [NormedAddCommGroup E] {u : α → E}
    (hu : AEStronglyMeasurable u μ) : two μ (fun x => ‖u x‖ₑ) = eLpNorm u 2 μ := by
  simpa [two] using (eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hu).symm

theorem ae_finite (hm : AEMeasurable f μ) (hf : two μ f < ⊤) : ∀ᵐ x ∂μ, f x < ⊤ := by
  have h := ENNReal.pow_lt_top (n := 2) hf
  rw [two_sq] at h
  filter_upwards [ae_lt_top' (hm.pow_const (2 : ℕ)) h.ne] with x hx
  exact (ENNReal.pow_lt_top_iff.mp hx).resolve_right two_ne_zero

/-- Minkowski on completed representatives, so null changes of coefficients
are harmless even when the drift depends on both times. -/
theorem minkowski [SFinite μ] [SFinite ν] (F : α → β → ℝ≥0∞)
    (hm : AEMeasurable (Function.uncurry F) (μ.prod ν)) :
    two ν (fun y => ∫⁻ x, F x y ∂μ) ≤ ∫⁻ x, two ν (F x) ∂μ := by
  let G := Function.curry (hm.mk (Function.uncurry F))
  have he : ∀ᵐ p ∂μ.prod ν, F p.1 p.2 = G p.1 p.2 := hm.ae_eq_mk
  have ht : ∀ᵐ p ∂ν.prod μ, F p.2 p.1 = G p.2 p.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae he
  refine (two_mono ?_).trans ((Minkowski.integral_le μ ν G hm.measurable_mk).trans_eq ?_)
  · filter_upwards [Measure.ae_ae_of_ae_prod ht] with y hy
    exact (lintegral_congr_ae hy).le
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  exact congrArg (· ^ (1/2 : ℝ)) (lintegral_congr_ae
    (hx.mono fun _ e => congrArg (· ^ 2) e.symm))

/-- The integral of the norm in the source variables belongs to L² in
the observation point. The source may itself be a product space. -/
structure Absolute (μ : Measure α) (F : Plane → α → Vec) : Prop where
  joint : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ)
  finite : two volume (fun y => ∫⁻ p, ‖F y p‖ₑ ∂μ) < ⊤

namespace Absolute

variable [SFinite μ] {F : Plane → α → Vec} {v : Field}

theorem ae_integrable (ha : Absolute μ F) : ∀ᵐ y, Integrable (F y) μ := by
  filter_upwards [ha.joint.prodMk_left,
    ae_finite ha.joint.eNorm.lintegral_prod_right' ha.finite] with y hm hf
  exact ⟨hm, hasFiniteIntegral_iff_eNorm.mpr hf⟩

theorem memLp (ha : Absolute μ F) :
    MemLp (fun y => ∫ p, F y p ∂μ) 2 volume := by
  have hm : AEStronglyMeasurable (fun y => ∫ p, F y p ∂μ) volume :=
    ha.joint.integral_prod_right'
  apply (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
  rw [← two_eq hm]
  exact (two_mono (ae_of_all _ fun _ => eNorm_integral_le_lintegral_eNorm _)).trans_lt ha.finite

/-- Absolute convergence for an arbitrary L² test, before any Fubini swap. -/
theorem test (ha : Absolute μ F) (hv : MemLp v 2 volume) :
    Integrable (fun q : Plane × α => inner ℝ (F q.1 q.2) (v q.1)) (volume.prod μ) := by
  have hm : AEStronglyMeasurable
      (fun q : Plane × α => inner ℝ (F q.1 q.2) (v q.1)) (volume.prod μ) :=
    ha.joint.inner hv.aestronglyMeasurable.comp_fst
  refine ⟨hm, hasFiniteIntegral_iff_eNorm.mpr ((lintegral_prod_le _).trans_lt ?_)⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    ha.joint.eNorm.lintegral_prod_right' hv.aestronglyMeasurable.eNorm
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hh
  refine lt_of_le_of_lt ?_ (hh.trans_lt (ENNReal.mul_lt_top ha.finite
    ((two_eq hv.aestronglyMeasurable).trans_lt hv.eLpNorm_lt_top)))
  apply lintegral_mono
  intro y
  change _ ≤ (∫⁻ p, ‖F y p‖ₑ ∂μ) * ‖v y‖ₑ
  rw [← lintegral_mul_const' _ _ eNorm_ne_top]
  exact lintegral_mono fun _ => eNorm_inner_le_eNorm _ _

theorem compact_test (ha : Absolute μ F) (hv : SmoothTest univ v) :
    Integrable (fun q : Plane × α => inner ℝ (F q.1 q.2) (v q.1)) (volume.prod μ) :=
  ha.test (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1)

theorem fubini (ha : Absolute μ F) (hv : MemLp v 2 volume) :
    (∫ y, inner ℝ (∫ p, F y p ∂μ) (v y)) = ∫ p, ∫ y, inner ℝ (F y p) (v y) ∂volume ∂μ := by
  refine Eq.trans ?_ (integral_integral_swap (ha.test hv))
  refine integral_congr_ae ?_
  filter_upwards [ha.ae_integrable] with y hy
  rw [real_inner_comm, ← integral_inner hy]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

end Absolute
end Norm

/-- Absolute convergence in the order L¹ in time of L² in space, with
the source point integrated in absolute value even at each time. -/
structure Duhamel (I : Set ℝ) (F : Plane → ℝ → Field) : Prop where
  joint : AEStronglyMeasurable (fun q : Plane × ST => F q.1 q.2.1 q.2.2)
    (volume.prod ((volume.restrict I).prod volume))
  finite : (∫⁻ s in I, two volume (fun y => ∫⁻ z, ‖F y s z‖ₑ)) < ⊤

namespace Duhamel

variable {I : Set ℝ} {F : Plane → ℝ → Field} {v : Field}

theorem absolute (hd : Duhamel I F) :
    Absolute ((volume.restrict I).prod volume) (fun y p => F y p.1 p.2) := by
  have hp := measurePreserving_prodAssoc (volume : Measure Plane) (volume.restrict I)
    (volume : Measure Plane)
  have hc := hd.joint.eNorm.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  have hm : AEMeasurable (fun q : (Plane × ℝ) × Plane => ‖F q.1.1 q.1.2 q.2‖ₑ)
      ((volume.prod (volume.restrict I)).prod volume) := hc
  refine ⟨hd.joint, (two_mono ?_).trans_lt ((minkowski
    (fun s y => ∫⁻ z, ‖F y s z‖ₑ) hm.lintegral_prod_right'.prod_swap).trans_lt hd.finite)⟩
  exact ae_of_all _ fun _ => lintegral_prod_le _

theorem ae_integrable (hd : Duhamel I F) :
    ∀ᵐ y, Integrable (Function.uncurry (F y)) ((volume.restrict I).prod volume) :=
  hd.absolute.ae_integrable

theorem integrates (hd : Duhamel I F) :
    ∀ᵐ y, Integrates I univ (F y) (∫ s in I, ∫ z, F y s z) := by
  filter_upwards [hd.ae_integrable] with y hy
  constructor
  · rw [dx, Measure.restrict_univ]
    exact hy.prod_right_ae
  · rw [dx, Measure.restrict_univ]
    exact hy.integral_prod_left
  rw [dx, Measure.restrict_univ]

theorem value (hd : Duhamel I F) :
    (fun y => ∫ p, F y p.1 p.2 ∂(volume.restrict I).prod volume) =ᵐ[volume]
    (fun y => ∫ s in I, ∫ z, F y s z) := by
  filter_upwards [hd.ae_integrable] with y hy using integral_prod _ hy

theorem memLp (hd : Duhamel I F) :
    MemLp (fun y => ∫ s in I, ∫ z, F y s z) 2 volume :=
  hd.absolute.memLp.ae_eq hd.value

theorem test (hd : Duhamel I F) (hv : MemLp v 2 volume) :
    Integrable (fun q : Plane × ST => inner ℝ (F q.1 q.2.1 q.2.2) (v q.1))
      (volume.prod ((volume.restrict I).prod volume)) :=
  hd.absolute.test hv

theorem compact_test (hd : Duhamel I F) (hv : SmoothTest univ v) :
    Integrable (fun q : Plane × ST => inner ℝ (F q.1 q.2.1 q.2.2) (v q.1))
      (volume.prod ((volume.restrict I).prod volume)) :=
  hd.absolute.compact_test hv

theorem fubini (hd : Duhamel I F) (hv : MemLp v 2 volume) :
    (∫ y, inner ℝ (∫ s in I, ∫ z, F y s z) (v y)) =
      ∫ s in I, ∫ z, ∫ y, inner ℝ (F y s z) (v y) := by
  refine Eq.trans ?_ ((hd.absolute.fubini hv).trans
    (integral_prod _ (hd.test hv).integral_prod_right))
  exact integral_congr_ae (hd.value.mono fun y hy => congrArg (inner ℝ · (v y)) hy.symm)

end Duhamel

section Kernels

/-- Integrable singularity of both spatial Young bounds. -/
def lag (τ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (τ ^ (-1/2 : ℝ))

def radial (n : ℕ) (τ : ℝ) (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (((radius x + Real.sqrt τ) ^ n)⁻¹)

theorem measurable_radial (n : ℕ) (τ : ℝ) : Measurable (radial n τ) := by
  unfold radial radius
  fun_prop

private theorem line_le {a p : ℝ} (ha : 0 < a) (hp : p ≤ -2) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((a + |x|) ^ p)) ≤
      2 * ENNReal.ofReal (a ^ (p + 1)) := by
  rw [HardyTime.lintegral_add_abs_rpow ha (by linarith), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (div_le_self (by positivity) (by linarith))) _

private theorem radial_le (n : ℕ) (hn : 3 ≤ n) {τ : ℝ} (ht : 0 < τ) :
    (∫⁻ x, radial n τ x) ≤ 2^n * (2 * (2 *
      ENNReal.ofReal (τ ^ ((1/2 : ℝ) * ((-(n : ℝ) + 1) + 1))))) := by
  let a := Real.sqrt τ
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  let f (x : Plane) := ENNReal.ofReal ((a + |x.1| + |x.2|) ^ (-(n:ℝ)))
  have hm : Measurable f := by unfold f; fun_prop
  have h (x : Plane) : radial n τ x ≤ 2 ^ n * f x := by
    have hr : 0 ≤ radius x := Real.sqrt_nonneg _
    have hx : |x.1| ≤ radius x := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hy : |x.2| ≤ radius x := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hxy : a + |x.1| + |x.2| ≤ 2 * (radius x + a) := by linarith
    unfold f radial
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hxy _
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul _ hm]
  apply mul_le_mul_right
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hi (x : ℝ) : (∫⁻ y : ℝ, f (x,y)) ≤ 2 * ENNReal.ofReal
      ((a + |x|) ^ (-(n:ℝ) + 1)) :=
    line_le (a := a + |x|) (p := -(n:ℝ)) (by positivity) (by linarith)
  refine (lintegral_mono hi).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  apply mul_le_mul_right
  refine (line_le ha (by linarith : -(n:ℝ) + 1 ≤ -2)).trans_eq ?_
  rw [show a = τ ^ (1/2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_mul ht.le]

theorem radial_three {τ : ℝ} (ht : 0 < τ) : (∫⁻ x, radial 3 τ x) ≤ 32 * lag τ := by
  refine (radial_le 3 (by decide) ht).trans_eq ?_
  norm_num [lag, ← mul_assoc]

theorem radial_two {τ : ℝ} (ht : 0 < τ) : two volume (radial 2 τ) ≤ 8 * lag τ := by
  have he (x : Plane) : radial 2 τ x ^ 2 = radial 4 τ x := by
    unfold radial
    rw [← ENNReal.ofReal_pow (by unfold radius; positivity), inv_pow, ← pow_mul]
  have hi := radial_le 4 (by decide) ht
  unfold two
  simp_rw [he]
  refine (ENNReal.rpow_le_rpow hi (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul ht.le]
  norm_num [lag]
  rw [show (64 : ℝ≥0∞) = 8 ^ 2 by norm_num, ← ENNReal.rpow_two, one_div,
    ENNReal.rpow_rpow_inv (by norm_num)]

end Kernels

section Young

variable {k f : Plane → ℝ≥0∞}

/-- Spatial Young bound. The displacement is arbitrary. -/
theorem young (hk : AEMeasurable k volume) (hf : AEMeasurable f volume) (d : Plane) :
    two volume (fun y => ∫⁻ z, k z * f (y - z - d)) ≤
      (∫⁻ z, k z) * two volume f := by
  let K := hk.mk k
  let G := hf.mk f
  have he (y : Plane) : (∫⁻ z, k z * f (y - z - d)) =
      ∫⁻ z, K z * G (y - d - z) := by
    simp_rw [sub_right_comm y _ d]
    refine lintegral_congr_ae ?_
    filter_upwards [hk.ae_eq_mk,
      (volume.measurePreserving_sub_left (y-d)).quasiMeasurePreserving.ae hf.ae_eq_mk]
      with z hz h using congrArg₂ (· * ·) hz h
  simp_rw [he]
  have ht : two volume (fun y => ∫⁻ z, K z * G (y-d-z)) =
      two volume (fun y => ∫⁻ z, K z * G (y-z)) := by
    unfold two
    rw [lintegral_sub_right_eq_self (fun y => (∫⁻ z, K z * G (y-z)) ^ 2) d]
  rw [ht]
  refine (Extension.convolution_two volume volume hk.measurable_mk hf.measurable_mk).trans_eq ?_
  rw [← lintegral_congr_ae hk.ae_eq_mk, two,
    lintegral_congr_ae (hf.ae_eq_mk.mono fun _ h => congrArg (· ^ 2) h)]

theorem young_flip (hk : AEMeasurable k volume) (hf : AEMeasurable f volume) (d : Plane) :
    two volume (fun y => ∫⁻ z, k (y - z - d) * f z) ≤
      (∫⁻ z, k z) * two volume f := by
  refine (two_mono ?_).trans (young hk hf d)
  filter_upwards with y
  simp_rw [sub_right_comm y _ d]
  rw [← lintegral_sub_left_eq_self (fun z => k z * f (y-d-z)) (y-d)]
  simp

theorem two_const_mul (a : ℝ≥0∞) (ha : a ≠ ⊤) (f : Plane → ℝ≥0∞) :
    two volume (fun y => a * f y) = a * two volume f := by
  unfold two
  simp_rw [mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr ha)).ne,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two a,
    one_div, ENNReal.rpow_rpow_inv (by norm_num)]

end Young

section Time

variable {E : Type} [NormedAddCommGroup E] {u : ℝ → Plane → E} {T t : ℝ}

theorem delay (ht : t ≤ T) : QuasiMeasurePreserving (fun τ => t-τ)
    (volume.restrict (Ioo 0 t)) (volume.restrict (Ioo 0 T)) :=
  (volume.measurePreserving_sub_left t).quasiMeasurePreserving.restrict
    (fun _ hτ => ⟨sub_pos.mpr hτ.2, (sub_lt_self t hτ.1).trans_le ht⟩)

theorem slices (hu : MemLp (Function.uncurry u) 2 (cylinder T)) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 T), MemLp (u s) 2 volume := by
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  filter_upwards [hu.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with s hm hs
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hs

/-- Time Young inequality after extension by zero. We only need its
almost-everywhere finiteness consequence on the original interval. -/
theorem lag_finite (hT : 0 < T) (hu : MemLp (Function.uncurry u) 2 (cylinder T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫⁻ τ in Ioo 0 t, lag τ * eLpNorm (u (t-τ)) 2 volume) < ⊤ := by
  let g := fun s => two volume (fun z => ‖u s z‖ₑ)
  let G := (Ioo 0 T).indicator g
  have hg : AEMeasurable G volume := by
    apply (aemeasurable_indicator_iff measurableSet_Ioo).mpr
    exact (hu.aestronglyMeasurable.eNorm.pow_const (2 : ℕ)).lintegral_prod_right'.pow_const _
  have he : two volume G = eLpNorm (Function.uncurry u) 2 (cylinder T) := by
    rw [← two_eq hu.aestronglyMeasurable]
    unfold two
    rw [FarSource.cylinder, lintegral_prod _ (hu.aestronglyMeasurable.eNorm.pow_const (2 : ℕ)),
      ← lintegral_indicator measurableSet_Ioo]
    congr 1
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo 0 T
    · rw [show G s = g s from indicator_of_mem hs _, indicator_of_mem hs]
      exact two_sq _ _
    simp [G, hs]
  have hl : Measurable lag := by unfold lag; fun_prop
  have hk : (∫⁻ τ in Ioo 0 T, lag τ) < ⊤ := by
    unfold lag
    rw [Window.lintegral_power hT (by norm_num)]
    exact ENNReal.ofReal_lt_top
  have hfin : two volume (hg.mk G) < ⊤ :=
    (two_mono (hg.ae_eq_mk.symm.le)).trans_lt (he.trans_lt hu.eLpNorm_lt_top)
  have hm : Measurable (fun t => ∫⁻ τ in Ioo 0 T, lag τ * hg.mk G (t-τ)) :=
    (hl.comp (measurable_snd (α := ℝ))).mul
      (hg.measurable_mk.comp (measurable_fst.sub measurable_snd)) |>.lintegral_prod_right'
  have ha := ae_finite hm.aemeasurable
    ((Extension.convolution_two (volume.restrict (Ioo 0 T)) volume hl hg.measurable_mk).trans_lt
      (ENNReal.mul_lt_top hk hfin))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae ha] with t ht ht'
  refine lt_of_le_of_lt ?_ ht'
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le))
  apply lintegral_mono_ae
  have hr := (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hg.ae_eq_mk
  filter_upwards [ae_restrict_of_ae hr, (delay ht.2.le).ae (slices hu),
    (delay ht.2.le).ae (ae_restrict_mem measurableSet_Ioo)] with τ hτ hmem hs
  change G (t-τ) = hg.mk G (t-τ) at hτ
  rw [← hτ, show G (t-τ) = g (t-τ) from indicator_of_mem hs _, ← two_eq hmem.aestronglyMeasurable]

end Time

section Estimates

variable {τ t T : ℝ} {h : Speed} {u : Scalar} {F : Plane → Field}

/-- For order one use the source in L¹ and the kernel in L². -/
theorem first_le (ht : 0 < τ) (hu : MemLp u 2 volume) (hs : tsupport u ⊆ annulus)
    (d : Plane) (i : Fin 2) :
    two volume (fun y => ∫⁻ z, ‖u z • Oseen.first i τ (y-z-d)‖ₑ) ≤
      (2816 * (factor 1 2 * 8)) * (lag τ * eLpNorm u 2 volume) := by
  have hb : Bound 2 u (eLpNorm u 2 volume) := ⟨hs,hu,le_rfl⟩
  have hm := young hu.aestronglyMeasurable.eNorm (measurable_radial 2 τ).aemeasurable d
  have hs' := hm.trans (mul_le_mul' (hb.mass one_le_two) (radial_two ht))
  calc
    _ ≤ two volume (fun y => 2816 * ∫⁻ z, ‖u z‖ₑ * radial 2 τ (y-z-d)) := by
      apply two_mono
      filter_upwards with y
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono fun z => ?_
      rw [eNorm_smul, mul_left_comm (2816:ℝ≥0∞)]
      exact mul_le_mul_right (Oseen.bounds.first i τ ht _) _
    _ ≤ 2816 * (factor 1 2 * eLpNorm u 2 volume * (8 * lag τ)) := by
      rw [two_const_mul _ (by finiteness)]
      exact mul_le_mul_right hs' _
    _ = _ := by ring

/-- Order two and the tensor contraction both use the spatial L¹ kernel. -/
theorem third_le {E : Type} [NormedAddCommGroup E] {f : Plane → E}
    (ht : 0 < τ) (hf : MemLp f 2 volume) (d : Plane)
    (hb : ∀ y z, ‖F y z‖ₑ ≤ 2816 * radial 3 τ (y-z-d) * ‖f z‖ₑ) :
    two volume (fun y => ∫⁻ z, ‖F y z‖ₑ) ≤
      (2816 * 32) * (lag τ * eLpNorm f 2 volume) := by
  have hm := young_flip (measurable_radial 3 τ).aemeasurable hf.aestronglyMeasurable.eNorm d
  rw [two_eq hf.aestronglyMeasurable] at hm
  calc
    _ ≤ two volume (fun y => 2816 * ∫⁻ z, radial 3 τ (y-z-d) * ‖f z‖ₑ) := by
      apply two_mono
      filter_upwards with y
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      exact lintegral_mono fun z => (hb y z).trans_eq (mul_assoc _ _ _)
    _ ≤ 2816 * (32 * lag τ * eLpNorm f 2 volume) := by
      rw [two_const_mul _ (by finiteness)]
      exact mul_le_mul_right (hm.trans (mul_le_mul_left (radial_three ht) _)) _
    _ = _ := by ring

def stress (h : Speed) (c : Coefficients) (t : ℝ) (y : Plane) (τ : ℝ) (z : Plane) : Vec :=
  Oseen.divergence τ (y - z - (distance h t τ, 0)) (c.force (t-τ) z)

theorem divergence_le (ht : 0 < τ) (x : Plane) (A : Tensor) :
    ‖Oseen.divergence τ x A‖ₑ ≤ 2816 * radial 3 τ x * ‖A‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, radial, ← ENNReal.ofReal_ofNat (n := 2816),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul' (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (((Oseen.divergence τ x).le_opNorm A).trans
    (mul_le_mul_of_nonneg_right (Oseen.divergence_opNorm_le ht x) (norm_nonneg _)))

theorem integrand_joint {b : ℝ → Scalar} {k : Flow} (hh : Start h) (ht : t ≤ T)
    (hb : Joint (Ioo 0 T) b) (hk : Measurable (Function.uncurry k)) :
    AEStronglyMeasurable (fun q : Plane × ST =>
      EnergyVector.integrand h b k t q.1 q.2.1 q.2.2) (volume.prod (cylinder t)) := by
  have hm : Measurable (fun q : Plane × ST =>
      k q.2.1 (q.1 - q.2.2 - (distance h t q.2.1, 0))) :=
    (EnergyVector.measurable_shifted hh hk).comp
      (((measurable_const.prodMk measurable_fst).prodMk measurable_snd.fst).prodMk
        measurable_snd.snd)
  exact (hb.comp_quasiMeasurePreserving
    (EnergyVector.delayMap ht)).comp_snd.smul hm.aestronglyMeasurable

end Estimates

variable {T t : ℝ} {h : Speed} {w : Flow} {c : Coefficients}

private theorem of_bound {F : Plane → ℝ → Field} {C : ℝ≥0∞} {a : ℝ → ℝ≥0∞}
    (hm : AEStronglyMeasurable (fun q : Plane × ST => F q.1 q.2.1 q.2.2)
      (volume.prod (cylinder t))) (hC : C < ⊤) (ha : (∫⁻ τ in Ioo 0 t, a τ) < ⊤)
    (hb : ∀ᵐ τ ∂volume.restrict (Ioo 0 t),
      two volume (fun y => ∫⁻ z, ‖F y τ z‖ₑ) ≤ C * a τ) : Duhamel (Ioo 0 t) F := by
  refine ⟨hm, (lintegral_mono_ae hb).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ hC.ne]
  exact ENNReal.mul_lt_top hC ha

theorem first (hd : WholeEnergy.Data T h w c) (i : Fin 2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Duhamel (Ioo 0 t) (EnergyVector.integrand h (c.first i) (Oseen.first i) t) := by
  filter_upwards [lag_finite hd.positive (hd.first i), ae_restrict_mem measurableSet_Ioo]
    with t ha ht
  have hC : (2816 * (factor 1 2 * 8) : ℝ≥0∞) < ⊤ := by
    have hf := factor_lt (p := 1) le_rfl (r := 2) one_le_two (by norm_num)
    finiteness
  refine of_bound (integrand_joint hd.start ht.2.le (hd.fields.first i)
    (Oseen.measurable_first i)) hC ha ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, (delay ht.2.le).ae (slices (hd.first i)),
    (delay ht.2.le).ae hd.support] with τ hτ hu hs
  exact first_le hτ.1 hu (hs i) (distance h t τ, 0) i

theorem second (hd : WholeEnergy.Data T h w c) (i j : Fin 2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Duhamel (Ioo 0 t) (EnergyVector.integrand h (c.second i j) (Oseen.second i j) t) := by
  filter_upwards [lag_finite hd.positive (hd.second i j), ae_restrict_mem measurableSet_Ioo]
    with t ha ht
  refine of_bound (integrand_joint hd.start ht.2.le (hd.fields.second i j)
    (Oseen.measurable_second i j)) (by finiteness : (2816 * 32 : ℝ≥0∞) < ⊤) ha ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, (delay ht.2.le).ae (slices (hd.second i j))]
    with τ hτ hu
  refine third_le hτ.1 hu (distance h t τ, 0) ?_
  intro y z
  rw [EnergyVector.integrand, eNorm_smul, mul_comm]
  exact mul_le_mul_left (Oseen.bounds.second i j τ hτ.1 _) _

theorem force_mem (hd : WholeEnergy.Data T h w c) :
    MemLp (Function.uncurry c.force) 2 (cylinder T) := by
  have he : cylinder T ≤ volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  refine (hd.force.mono_measure he).ae_eq ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Plane))).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T)))] with p hp
  exact congrFun (indicator_of_mem hp c.force) p.2

theorem stress_joint (hd : WholeEnergy.Data T h w c) (ht : t ≤ T) :
    AEStronglyMeasurable (fun q : Plane × ST => stress h c t q.1 q.2.1 q.2.2)
      (volume.prod (cylinder t)) := by
  have hd' : Measurable (fun q : Plane × ST => distance h t q.2.1) :=
    (EnergyVector.measurable_distance hd.start).comp
      ((measurable_const (a := t)).prodMk measurable_snd.fst)
  have hk : Measurable (fun q : Plane × ST =>
      (q.2.1, q.1 - q.2.2 - (distance h t q.2.1, (0:ℝ)))) :=
    measurable_snd.fst.prodMk ((measurable_fst.sub measurable_snd.snd).sub
      (hd'.prodMk measurable_const))
  have hm := Oseen.measurable_divergence.comp hk
  have hf : AEStronglyMeasurable (fun q : Plane × ST => c.force (t-q.2.1) q.2.2)
      (volume.prod (cylinder t)) :=
    (hd.fields.force.comp_quasiMeasurePreserving (EnergyVector.delayMap ht)).comp_snd
  have hev : Continuous fun p : (Tensor →L[ℝ] Vec) × Tensor => p.1 p.2 :=
    continuous_fst.clm_apply continuous_snd
  exact hev.comp_aestronglyMeasurable (hm.aestronglyMeasurable.prodMk hf)

theorem force (hd : WholeEnergy.Data T h w c) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), Duhamel (Ioo 0 t) (stress h c t) := by
  have hf := force_mem hd
  filter_upwards [lag_finite hd.positive hf, ae_restrict_mem measurableSet_Ioo] with t ha ht
  refine of_bound (stress_joint hd ht.2.le) (by finiteness : (2816 * 32 : ℝ≥0∞) < ⊤) ha ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, (delay ht.2.le).ae (slices hf)]
    with τ hτ hu
  exact third_le hτ.1 hu (distance h t τ, 0) (fun _ _ => divergence_le hτ.1 _ _)

def gaussian (h : Speed) (w : Flow) (t : ℝ) (y z : Plane) : Vec :=
  Adjoint.heatDensity t (y - (z + (distance h t t, 0))) • w 0 z

theorem heat (hd : WholeEnergy.Data T h w c) (ht : 0 < t) :
    Absolute volume (gaussian h w t) := by
  have hu := (hd.velocity 0 ⟨le_rfl,hd.positive.le⟩).1
  have hk : Integrable (Adjoint.heatDensity t) :=
    Integrable.of_integral_ne_zero (by rw [Adjoint.integral_heatDensity ht]; exact one_ne_zero)
  have hm : Continuous (fun p : Plane × Plane =>
      Adjoint.heatDensity t (p.1 - (p.2 + (distance h t t, 0)))) :=
    (Adjoint.continuous_heatDensity t).comp (continuous_fst.sub
      (continuous_snd.add continuous_const))
  refine ⟨hm.aestronglyMeasurable.smul hu.aestronglyMeasurable.comp_snd, ?_⟩
  simp only [gaussian, eNorm_smul, ← sub_sub]
  refine (young_flip hk.aestronglyMeasurable.eNorm hu.aestronglyMeasurable.eNorm
    (distance h t t, 0)).trans_lt (ENNReal.mul_lt_top
      (hasFiniteIntegral_iff_eNorm.mp hk.hasFiniteIntegral) ?_)
  exact (two_eq hu.aestronglyMeasurable).trans_lt hu.eLpNorm_lt_top

section Displacement

open ShiftDrift (primitive extendOne primitive_sub start_range)

theorem primitive_eq (h : Speed) (ht : 0 ≤ t) :
    primitive (extendOne h) t = primitive h t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact fun _ hx => ite_eq_right (not_lt.mpr hx.1)

theorem primitive_distance (h : Speed) (ht : 0 < t) :
    primitive (extendOne h) t = distance h t t := by
  rw [primitive_eq h ht.le, distance, sub_self]
  rfl

theorem propagated_eq (h : Speed) (w : Flow) (ht : 0 < t) (y : Plane) :
    Extension.propagated h (w 0) t y = ∫ z, gaussian h w t y z := by
  rw [Extension.propagated, Extension.heat, primitive_distance h ht]
  simp_rw [gaussian, sub_right_comm y (distance h t t, 0), sub_sub]

/-- Original source-time integrand in the clipped stress potential. -/
def past (T : ℝ) (h : Speed) (c : Coefficients) (t : ℝ) (y : Plane) (s : ℝ) (z : Plane) : Vec :=
  Oseen.divergence (t-s) (y-z-(primitive (extendOne h) t - primitive (extendOne h) s, 0))
    (WholeEnergy.clipped T c.force s z)

theorem past_eq (hh : Start h) (ht : t ≤ T) (c : Coefficients) (y z : Plane)
    {s : ℝ} (hs : s ∈ Ioo 0 t) :
    past T h c t y s z = stress h c t y (t-s) z := by
  have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht⟩
  rw [past, WholeEnergy.clipped, indicator_of_mem hs',
    primitive_eq h (hs.1.trans hs.2).le, primitive_eq h hs.1.le,
    primitive_sub hh.1.measurable (start_range hh), stress, distance, sub_sub_cancel]

theorem past_zero {s : ℝ} (hs : s ≤ 0) (T : ℝ) (h : Speed) (c : Coefficients)
    (t : ℝ) (y z : Plane) : past T h c t y s z = 0 := by
  rw [past, WholeEnergy.clipped, indicator_of_notMem (show s ∉ Ioo 0 T from
    fun h => hs.not_gt h.1)]
  exact map_zero _

private theorem reflect {E : Type} [Zero E] (hh : Start h) (ht : t ≤ T)
    (c : Coefficients) (A : (Plane → Field) → E) (hA : A 0 = 0) (s : ℝ) :
    (Iio t).indicator (fun r => A (fun y => past T h c t y r)) s =
    (Ioo 0 t).indicator (fun τ => A (fun y => stress h c t y τ)) (t-s) := by
  by_cases hs : s < t
  · rw [indicator_of_mem (mem_Iio.mpr hs)]
    by_cases hp : 0 < s
    · rw [indicator_of_mem (show t - s ∈ Ioo 0 t from ⟨sub_pos.mpr hs, sub_lt_self _ hp⟩)]
      exact congrArg A (funext fun y => funext fun z => past_eq hh ht c y z ⟨hp,hs⟩)
    rw [indicator_of_notMem (show t - s ∉ Ioo 0 t from
      fun h => hp (by linarith [h.2]))]
    exact (congrArg A (show (fun y => past T h c t y s) = 0 from funext fun y =>
      funext fun z => past_zero (not_lt.mp hp) _ _ _ _ y z)).trans hA
  rw [indicator_of_notMem (show s ∉ Iio t from hs),
    indicator_of_notMem (show t - s ∉ Ioo 0 t from fun h => hs (sub_pos.mp h.1))]

/-- Reflection and truncation are exact even before using Fubini. -/
theorem potential_eq (hh : Start h) (ht : t ≤ T) (c : Coefficients) (y : Plane) :
    potential h Oseen.divergence (WholeEnergy.clipped T c.force) t y =
      ∫ τ in Ioo 0 t, ∫ z, stress h c t y τ z := by
  change (∫ s in Iio t, ∫ z, past T h c t y s z) = _
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo,
    ← integral_sub_left_eq_self ((Ioo 0 t).indicator
      (fun τ => ∫ z, stress h c t y τ z)) volume t]
  exact integral_congr_ae (ae_of_all _ (reflect hh ht c (fun F => ∫ z, F y z) (by simp)))

theorem past_duhamel (hd : WholeEnergy.Data T h w c) (ht : t ≤ T)
    (hf : Duhamel (Ioo 0 t) (stress h c t)) : Duhamel (Iio t) (past T h c t) := by
  constructor
  · have hp : Measurable (primitive (extendOne h)) :=
      (intervalIntegral.continuous_primitive
        (ShiftDrift.intervalIntegrable (ShiftDrift.extendOne_measurable hd.start.1.measurable)
          (ShiftDrift.extendOne_range hd.start)) 0).measurable
    have hk : Measurable (fun q : Plane × ST =>
        (t-q.2.1, q.1-q.2.2-(primitive (extendOne h) t - primitive (extendOne h) q.2.1, (0:ℝ)))) :=
      (measurable_const.sub measurable_snd.fst).prodMk
        ((measurable_fst.sub measurable_snd.snd).sub
          ((measurable_const.sub (hp.comp measurable_snd.fst)).prodMk measurable_const))
    have hm := Oseen.measurable_divergence.comp hk
    have hle : (volume.restrict (Iio t)).prod (volume : Measure Plane) ≤ volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_mono Measure.restrict_le_self le_rfl
    have hev : Continuous fun p : (Tensor →L[ℝ] Vec) × Tensor => p.1 p.2 :=
      continuous_fst.clm_apply continuous_snd
    exact hev.comp_aestronglyMeasurable (hm.aestronglyMeasurable.prodMk
      (hd.force.aestronglyMeasurable.mono_measure hle).comp_snd)
  have he := reflect hd.start ht c (fun F => two volume (fun y => ∫⁻ z, ‖F y z‖ₑ))
    (by simp [two])
  rw [← lintegral_indicator measurableSet_Iio, lintegral_congr he,
    lintegral_sub_left_eq_self, lintegral_indicator measurableSet_Ioo]
  exact hf.finite

end Displacement

/-- Simultaneous control of the seven time convolutions and the initial
field. Both the original source-time and the lag forms are available. -/
structure Convergence (T : ℝ) (h : Speed) (w : Flow) (c : Coefficients) (t : ℝ) : Prop where
  initial : Absolute volume (gaussian h w t)
  first : ∀ i, Duhamel (Ioo 0 t) (EnergyVector.integrand h (c.first i) (Oseen.first i) t)
  second : ∀ i j, Duhamel (Ioo 0 t) (EnergyVector.integrand h (c.second i j) (Oseen.second i j) t)
  force : Duhamel (Ioo 0 t) (stress h c t)
  potential : Duhamel (Iio t) (past T h c t)
  time : t ∈ Ioo 0 T

theorem convergence (hd : WholeEnergy.Data T h w c) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), Convergence T h w c t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr (first hd),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (second hd i)), force hd] with t ht h₁ h₂ hf
  exact ⟨heat hd ht.1, h₁, h₂, hf, past_duhamel hd ht.2.le hf, ht⟩

theorem Convergence.annular_memLp (hc : Convergence T h w c t) :
    MemLp (EnergyVector.annularFlow h c Oseen.J t) 2 volume := by
  unfold EnergyVector.annularFlow
  exact (memLp_finsetSum _ fun i _ => (hc.first i).memLp).add
    (memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (hc.second i j).memLp)

theorem Convergence.propagated_memLp (hc : Convergence T h w c t) :
    MemLp (Extension.propagated h (w 0) t) 2 volume := by
  rw [funext (propagated_eq h w hc.time.1)]
  exact hc.initial.memLp

theorem Convergence.memLp (hc : Convergence T h w c t) :
    MemLp (rhs T h w c t) 2 volume :=
  hc.annular_memLp.add (hc.propagated_memLp.add hc.potential.memLp)

theorem memLp_rhs (hd : WholeEnergy.Data T h w c) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (rhs T h w c t) 2 volume :=
  (convergence hd).mono fun _ hc => hc.memLp

theorem Convergence.convolutions (hc : Convergence T h w c t) :
    ∀ᵐ y, EnergyVector.Convolutions h c Oseen.J t y (EnergyVector.annularFlow h c Oseen.J t y) := by
  filter_upwards [ae_all_iff.mpr (fun i => (hc.first i).integrates),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => (hc.second i j).integrates))]
    with y h₁ h₂
  exact ⟨fun i => EnergyVector.convolution h (c.first i) (Oseen.first i) t y,
    fun i j => EnergyVector.convolution h (c.second i j) (Oseen.second i j) t y, h₁, h₂, rfl⟩

end Finn.PlaneEnergy
