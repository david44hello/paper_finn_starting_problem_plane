-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Weak
public import Finn.Far
public import Finn.WakeMass
public import Finn.WindowCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Tested

open Finn.Weak

/-! Spatial domains for the two tests in Lemma 6. The stress is only
measurable on the product in the definition of a solution. We obtain
L² stress slices almost everywhere, which suffices for the Lebesgue term. -/

variable {K Ω : Set Plane} {P : Trajectory} {T : Evolution} {E f g : Field}
  {s t : ℝ} {p : ℝ≥0∞}

theorem measurable_exterior (hK : Body K) (a : ℝ) : MeasurableSet (exterior K a) :=
  (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by
    fun_prop)).isClosed.measurableSet.compl

theorem speed (hp : P.Admissible) : MeasurableSpeed P.h :=
  ⟨P.h.mono'.measurable, drive_bounds hp⟩

theorem earlier (hp : P.Admissible) (ht : t ∈ P.I) (hst : s < t) : s ∈ P.I := by
  rcases hp.1 with h | ⟨u, h⟩ <;> rw [h] at ht ⊢
  · exact mem_univ _
  · exact hst.trans ht

theorem velocity_memLp (hp : P.Solution K T E) (ht : t ∈ P.I) :
    MemLp (P.v t) 4 (dx (exterior K P.a)) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  exact (le_iSup₂ (f := fun r _ => eLpNorm (P.v r) 4 (dx (exterior K P.a))) t ht).trans_lt
    hp.2.2.2.2.2.2.1

theorem lift_memLp (hE : Lift E) : MemLp E p volume :=
  hE.1.continuous.memLp_of_hasCompactSupport hE.2.1

theorem z_memLp (hE : Lift E) (hp : P.Solution K T E) (ht : t ∈ P.I) :
    MemLp (P.z E t) 4 (dx (exterior K P.a)) :=
  (velocity_memLp hp ht).add (((lift_memLp hE).restrict _).const_smul _)

theorem smooth_Dx (hf : SmoothTest Ω f) (i : Fin 2) : SmoothTest Ω (Dx i f) :=
  ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hf.2.1.fderiv_apply ℝ (axis i), (tsupport_fderiv_apply_subset ℝ (axis i)).trans hf.2.2⟩

theorem dx_memLp (hE : Lift E) : MemLp (Dx 0 E) p volume := by
  have h := smooth_Dx (show SmoothTest univ E from ⟨hE.1, hE.2.1, subset_univ _⟩) 0
  exact h.1.continuous.memLp_of_hasCompactSupport h.2.1

theorem lap_memLp (hE : Lift E) : MemLp (lap E) p volume := by
  refine memLp_finsetSum _ fun i _ => ?_
  have h := smooth_Dx (smooth_Dx (show SmoothTest univ E from
    ⟨hE.1, hE.2.1, subset_univ _⟩) i) i
  exact h.1.continuous.memLp_of_hasCompactSupport h.2.1

theorem source_memLp (hE : Lift E) (P : Trajectory) (r : ℝ) :
    MemLp (source P E r) p volume :=
  ((dx_memLp hE).const_smul _).sub ((lap_memLp hE).const_smul _)

/-- The weight removed from the Z supremum is square integrable on the wake. -/
theorem wake_inv_sq_memLp : MemLp (fun y => (wake y ^ 2)⁻¹) 2 (dx far) := by
  have hm : Measurable (fun y => (wake y ^ 2)⁻¹) := by unfold wake; fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  have heq (y : Plane) : ‖((wake y ^ 2)⁻¹) ^ 2‖ₑ = ENNReal.ofReal ((wake y ^ 4)⁻¹) := by
    rw [Real.eNorm_eq_ofReal (by positivity), inv_pow, ← pow_mul]
  simp only [HasFiniteIntegral, heq, dx]
  exact (lintegral_mono_set (fun _ hy => Far.one_le_wake hy)).trans_lt
    ((WakeMass.lintegral_wake_inv_four_ge one_pos).trans_lt ENNReal.ofReal_lt_top)

theorem matrix_memLp_of_sizeZ {F : Force} (hZ : sizeZ Ω F < ⊤) :
    MemLp (fun y => matrixSize (F y)) 2 (dx Ω) := by
  obtain ⟨hn, hf⟩ := ENNReal.add_lt_top.mp hZ
  have : IsFiniteMeasure (volume.restrict (near Ω)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono
      (show near Ω ⊆ Geometry.closedDisk 2 from fun y hy =>
        show radius y ≤ 2 from (show radius y < 2 from hy.2).le)).trans_lt
        (Geometry.isCompact_closedDisk 2).measure_lt_top).ne
  have hnear : MemLp (fun y => matrixSize (F y)) 3 (volume.restrict (near Ω)) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr hn
  have hweighted : MemLp (fun y => wake y ^ 2 * matrixSize (F y)) ⊤ (dx far) :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr hf
  have hfar : MemLp (fun y => matrixSize (F y)) 2 (dx far) := by
    have hmul : MemLp _ 2 (dx far) := wake_inv_sq_memLp.mul hweighted
    refine hmul.ae_eq ?_
    have hm : MeasurableSet far := measurableSet_le measurable_const (by unfold radius; fun_prop)
    filter_upwards [ae_restrict_mem hm] with y hy
    have hw : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hy)
    exact inv_mul_cancel_left₀ (pow_ne_zero 2 hw.ne') _
  refine ((hnear.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).add_measure hfar).mono_measure
    (le_trans (Measure.restrict_mono ?_ le_rfl) (Measure.restrict_union_le _ _))
  intro y hy
  rcases lt_or_ge (radius y) 2 with h | h
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr h

theorem stress_memLp_of_sizeZ {F : Force} (hF : AEStronglyMeasurable F (dx Ω))
    (hZ : sizeZ Ω F < ⊤) : MemLp F 2 (dx Ω) := by
  refine (matrix_memLp_of_sizeZ hZ).of_le hF (ae_of_all _ fun y => ?_)
  rw [matrixSize, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖F y j‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i))

theorem stress_memLp_ae (hp : P.Solution K T E) (ht : t ∈ P.I) (s : ℝ) :
    ∀ᵐ r ∂volume.restrict (Ioo s t), MemLp (P.F r) 2 (dx (exterior K P.a)) := by
  have : SFinite (dx (exterior K P.a)) := by unfold dx; infer_instance
  have hsub : Ioo s t ⊆ P.I := fun _ hr => earlier hp.2.2.1 ht hr.2
  have hm := hp.2.2.2.2.1.prodMk_left
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hm,
    ae_restrict_mem measurableSet_Ioo] with r hr hi
  exact stress_memLp_of_sizeZ hr ((le_iSup₂
    (f := fun u _ => sizeZ (exterior K P.a) (P.F u)) r (hsub hi)).trans_lt hp.2.2.2.2.2.2.2.1)

/-! The two Hölder pairs. L² suffices for both lift terms. The homogeneous
term uses L⁴ and L^(4/3), since the ancient velocity need not be in L². -/

theorem integrable_inner {μ : Measure Plane} {q : ℝ≥0∞} [ENNReal.HolderTriple p q 1]
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun y => inner ℝ (f y) (g y)) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

theorem conjugate : ENNReal.HolderTriple 4 (4/3) 1 := by
  apply ENNReal.HolderTriple.of_toReal
  constructor <;> norm_num

theorem norm_dot_le (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖dot f g‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have he : dot f g = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [dot, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hy hz
    rw [hy, hz]
  rw [he, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact norm_inner_le_norm _ _

theorem dot_indicator_left (hm : MeasurableSet Ω) (f g : Field) :
    dot (Ω.indicator f) g = pairing Ω f g := by
  rw [dot, pairing, dx, ← integral_indicator hm]
  congr 1
  funext y
  by_cases hy : y ∈ Ω <;> simp [hy]

theorem dot_indicator_right (hm : MeasurableSet Ω) (f g : Field) :
    dot f (Ω.indicator g) = pairing Ω f g := by
  rw [dot, pairing, dx, ← integral_indicator hm]
  congr 1
  funext y
  by_cases hy : y ∈ Ω <;> simp [hy]

theorem pairing_indicator (hm : MeasurableSet Ω) (f g : Field) :
    pairing Ω (Ω.indicator f) g = pairing Ω f g := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hm] with y hy
  rw [indicator_of_mem hy]

theorem dot_sub_left {u v w : Field}
    (hu : Integrable (fun y => inner ℝ (u y) (w y)))
    (hv : Integrable (fun y => inner ℝ (v y) (w y))) :
    dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, inner_sub_left, integral_sub hu hv]

theorem dot_sub_right {u v w : Field}
    (hv : Integrable (fun y => inner ℝ (u y) (v y)))
    (hw : Integrable (fun y => inner ℝ (u y) (w y))) :
    dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, inner_sub_right, integral_sub hv hw]

theorem dot_smul_left (c : ℝ) (f g : Field) : dot (c • f) g = c * dot f g := by
  simp only [dot, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

theorem pairing_add {u v : Field}
    (hu : Integrable (fun y => inner ℝ (u y) (g y)) (dx Ω))
    (hv : Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω)) :
    pairing Ω (u + v) g = pairing Ω u g + pairing Ω v g := by
  simp only [pairing, Pi.add_apply, inner_add_left, integral_add hu hv]

theorem pairing_eq_dot (hm : MeasurableSet Ω) (hg : tsupport g ⊆ Ω) (f : Field) :
    pairing Ω f g = dot f g := by
  rw [← dot_indicator_right hm, Set.indicator_eq_self.mpr ((subset_tsupport g).trans hg)]

theorem final_pairing (hK : Body K) (hE : Lift E) (hp : P.Solution K T E)
    (ht : t ∈ P.I) (hg : SmoothTest (exterior K P.a) g) :
    pairing (exterior K P.a) (P.z E t) g =
      dot ((exterior K P.a).indicator (P.v t)) g + dot ((P.lam * P.h t) • E) g := by
  have hm := measurable_exterior hK P.a
  have hg' : MemLp g (4/3) volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  have := conjugate
  rw [Trajectory.z, pairing_add (integrable_inner (velocity_memLp hp ht) (hg'.restrict _))
    (integrable_inner (((lift_memLp (p := 4) hE).restrict _).const_smul _) (hg'.restrict _)),
    dot_indicator_left hm, pairing_eq_dot hm hg.2.2 ((P.lam * P.h t) • E)]

end Finn.Tested
