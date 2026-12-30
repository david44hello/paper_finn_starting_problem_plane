-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Compact
public import Finn.Far
public import Finn.WakeMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Smoothing

/-! Spatial estimates before Lemma 5. On the far region both powers needed
below are controlled by the inverse fourth moment of the wake. -/

variable {K Ω : Set Plane} {T : Evolution} {E : Field} {Q : Trajectory}

private theorem far_meas : MeasurableSet far :=
  measurableSet_le measurable_const (by unfold radius; fun_prop)

private theorem split (f : Plane → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm f p (dx Ω) ≤ eLpNorm f p (dx (near Ω)) + eLpNorm f p (dx far) := by
  have h := eLpNorm_add_le (f := farᶜ.indicator f) (g := far.indicator f) (μ := dx Ω) hp
  rw [add_comm, indicator_self_add_compl,
    eLpNorm_indicator_eq_eLpNorm_restrict far_meas.compl.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict far_meas.nullMeasurableSet,
    dx, Measure.restrict_restrict far_meas.compl, Measure.restrict_restrict far_meas] at h
  refine h.trans (add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ ?_))
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ inter_subset_left)))
  exact fun y hy => ⟨hy.2, show radius y < 2 from lt_of_not_ge hy.1⟩

private theorem far_weight (f : Plane → ℝ) (k : ℕ) {p : ℝ≥0∞} (hp : 0 < p) :
    eLpNorm f p (dx far) ≤ eLpNorm (fun y => wake y ^ k * f y) ⊤ (dx far) *
      eLpNorm (fun y => (wake y ^ k)⁻¹) p (dx far) := by
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos p hp)
  filter_upwards [ae_restrict_mem far_meas] with y hy
  have hw : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hy)
  change f y = wake y ^ k * f y * (wake y ^ k)⁻¹
  rw [mul_comm, inv_mul_cancel_left₀ (pow_ne_zero k hw.ne')]

private theorem far_power {p k : ℕ} (hp : 0 < p) (hk : 4 ≤ k*p) :
    eLpNorm (fun y => (wake y ^ k)⁻¹) (p : ℝ≥0∞) (dx far) ^ p ≤ 64 := by
  have hm : Measurable (fun y => (wake y ^ k)⁻¹) := by unfold wake; fun_prop
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := dx far) (p := (p : ℝ≥0))
    (by positivity) hm.aestronglyMeasurable
  simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at he
  rw [he, dx]
  refine (setLIntegral_mono' far_meas (g := fun y => ENNReal.ofReal ((wake y ^ 4)⁻¹))
    ?_).trans ((lintegral_mono_set (fun _ hy => Far.one_le_wake hy)).trans
    ((WakeMass.lintegral_wake_inv_four_ge one_pos).trans_eq (by norm_num)))
  intro y hy
  have hw := Far.one_le_wake hy
  have hw' := zero_lt_one.trans_le hw
  rw [Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_pow (by positivity),
    inv_pow, ← pow_mul]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (pow_le_pow_right₀ hw hk))

/-- The matrix norm here is the Euclidean column norm used in Lemma 2. -/
theorem tensorNorm_three (Ω : Set Plane) (F : Force) :
    tensorNorm Ω F 3 ≤ 4 * sizeZ Ω F := by
  let f : Plane → ℝ := fun y => matrixSize (F y)
  have hw : eLpNorm (fun y => (wake y ^ 2)⁻¹) 3 (dx far) ≤ 4 := by
    have h := far_power (p := 3) (k := 2) (by decide) (by decide)
    norm_num at h
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < ((3:ℕ):ℝ))).mp
    rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    norm_num
    exact h
  refine (split (Ω := Ω) f (by norm_num : (1:ℝ≥0∞) ≤ 3)).trans ?_
  rw [sizeZ, zSlice, mul_add]
  refine add_le_add (le_mul_of_one_le_left' (by norm_num)) ((far_weight f 2 (by norm_num)).trans ?_)
  rw [mul_comm (4 : ℝ≥0∞)]
  exact mul_le_mul_right hw _

/-- Joint measurability yields the raw tensor membership for almost every
time. The slice supremum alone bounds the scalar matrix norm at every time. -/
theorem stress_ae (hq : Q.Solution K T E) {t : ℝ} (ht : t ∈ Q.I) (s : ℝ) :
    ∀ᵐ r ∂volume.restrict (Ioo s t),
      MemLp (Q.F r) 3 (dx (exterior K Q.a)) ∧
      tensorNorm (exterior K Q.a) (Q.F r) 3 ≤ 4 * Q.Z K := by
  have : SFinite (dx (exterior K Q.a)) := by unfold dx; infer_instance
  have hs : Ioo s t ⊆ Q.I := by
    intro r hr
    rcases hq.2.2.1.1 with h | ⟨b,h⟩ <;> rw [h] at ht ⊢
    · exact mem_univ _
    · exact hr.2.trans ht
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hq.2.2.2.2.1.prodMk_left,
    ae_restrict_mem measurableSet_Ioo] with r hm hr
  have h := (tensorNorm_three _ (Q.F r)).trans
    (mul_le_mul_right (le_biSup (fun u => sizeZ (exterior K Q.a) (Q.F u)) (hs hr)) 4)
  refine ⟨(memLp_iff_eLpNorm_of_pos (by norm_num)).mpr ?_, h⟩
  have hZ := hq.2.2.2.2.2.2.2.1
  refine (eLpNorm_mono_ae_real hm (g := fun y => matrixSize (Q.F r y)) ?_).trans_lt
    (h.trans_lt (by finiteness))
  apply ae_of_all
  intro y
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ matrixSize _ from Real.sqrt_nonneg _)).mpr
  intro i
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖Q.F r y j‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i))

/-- L⁴ from X. The hypothesis on measurability is on the vector, since
sizeX sees only its norm. -/
theorem four_le_sizeX {u : Field} (hu : AEStronglyMeasurable u (dx Ω)) :
    eLpNorm u 4 (dx Ω) ≤ 4 * sizeX Ω u := by
  have hw : eLpNorm (fun y => (wake y ^ 1)⁻¹) 4 (dx far) ≤ 4 := by
    have h := far_power (p := 4) (k := 1) (by decide) (by decide)
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < ((4:ℕ):ℝ))).mp
    rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    norm_num at h ⊢
    exact h.trans (by norm_num)
  rw [← eLpNorm_norm _ hu, sizeX, xSlice, mul_add]
  refine (split _ (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (by norm_num : (4:ℝ≥0∞) ≤ 6) (by norm_num)).trans ?_
    rw [mul_comm (4:ℝ≥0∞), dx, Measure.restrict_apply_univ]
    apply mul_le_mul_right
    have hvol : volume (near Ω) ≤ 16 :=
      (measure_mono (show near Ω ⊆ disk 2 from inter_subset_right)).trans
        ((Compact.volume_disk_le 2).trans (by norm_num))
    refine (ENNReal.rpow_le_rpow hvol (by norm_num)).trans ?_
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < ((12:ℕ):ℝ))).mp
    rw [← ENNReal.rpow_mul, ENNReal.rpow_natCast]
    norm_num
  · have h := far_weight (fun y => ‖u y‖) 1 (by norm_num : (0:ℝ≥0∞) < 4)
    rw [mul_comm (4:ℝ≥0∞)]
    simpa only [pow_one, dx] using h.trans (mul_le_mul_right hw _)

end Finn.Smoothing
