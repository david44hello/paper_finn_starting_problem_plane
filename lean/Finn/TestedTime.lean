-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TestedDual
public import Finn.ShiftDrift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Tested

open Finn.Weak

/-! Time integrability for Lemma 6. The only measurability assumed of
the exterior adjoint is weak L² measurability in Lebesgue time. For the
Stieltjes term, the exterior time integral already exists by (9). The
free integrand is measurable for either measure, including a singular one. -/

variable {K : Set Plane} {T : Evolution} {P : Trajectory} {E f g : Field}
  {a s t : ℝ} {h : Speed} {μ : Measure ℝ} {U : Flow}

def AdjointMeasurable (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ,
    ∀ g : Field, SmoothTest (exterior K a) g → (∀ y, divV g y = 0) →
    ∀ f : Field, MemLp f 2 (dx (exterior K a)) →
      AEStronglyMeasurable (fun r => pairing (exterior K a) f (T.adjoint a h t r g))
        (volume.restrict (Iio t))

/-- A jointly measurable adjoint on the fluid suffices. -/
theorem adjointMeasurable_of_prod (hm :
    ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ,
    ∀ g : Field, SmoothTest (exterior K a) g → (∀ y, divV g y = 0) →
      AEStronglyMeasurable (fun p : ℝ × Plane => T.adjoint a h t p.1 g p.2)
        ((volume.restrict (Iio t)).prod (dx (exterior K a)))) : AdjointMeasurable K T := by
  intro a ha h hh t g hg hdiv f hf
  have : SFinite (dx (exterior K a)) := by unfold dx; infer_instance
  exact (hf.aestronglyMeasurable.comp_snd.inner (𝕜 := ℝ)
    (hm a ha h hh t g hg hdiv)).integral_prod_right'

private theorem measurable_kernel {d : ℝ → ℝ} (hd : Continuous d) (t : ℝ) :
    Measurable (fun q : (ℝ × Plane) × Plane =>
      Adjoint.heatDensity (t - q.1.1) (q.1.2 + (d q.1.1, 0) - q.2)) := by
  unfold Adjoint.heatDensity radius
  fun_prop

/-- The displacement is an interval primitive. The Gaussian integral is
jointly measurable in earlier time and space, with the diagonal set apart. -/
theorem measurable_free (hh : MeasurableSpeed h) (hg : Continuous g) (t : ℝ) :
    Measurable (fun p : ℝ × Plane => freeAdjoint h t (t-p.1) g p.2) := by
  let d := fun r => ∫ u in r..t, h u
  have hd : Continuous d := by
    unfold d
    simp only [intervalIntegral.integral_symm t]
    exact (intervalIntegral.continuous_primitive
      (ShiftDrift.intervalIntegrable hh.1 hh.2) t).neg
  let F := fun (p : ℝ × Plane) (z : Plane) =>
    Adjoint.heatDensity (t - p.1) (p.2 + (d p.1, 0) - z) • g z
  have hm : Measurable (Function.uncurry F) :=
    (measurable_kernel hd t).smul (hg.measurable.comp measurable_snd)
  have hi : Measurable (fun p => ∫ z, F p z) :=
    hm.stronglyMeasurable.integral_prod_right.measurable
  simp only [freeAdjoint, sub_sub_cancel]
  exact Measurable.ite (measurableSet_eq_fun (measurable_const.sub measurable_fst)
    measurable_const) (hg.measurable.comp measurable_snd) hi

/-- Uniform L² control and weak measurability on an open observation interval. -/
structure Samples (U : Flow) (s t : ℝ) (μ : Measure ℝ) : Prop where
  meas : ∀ f : Field, MemLp f 2 volume →
    AEStronglyMeasurable (fun r => dot f (U r)) (μ.restrict (Ioo s t))
  bound : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ r ∈ Ioo s t, eLpNorm (U r) 2 volume ≤ C

theorem free_samples (hh : MeasurableSpeed h) (hg : test g) (s t : ℝ) (μ : Measure ℝ) :
    Samples (fun r => freeAdjoint h t (t-r) g) s t μ := by
  have hm : MemLp g 2 volume := hg.1.1.continuous.memLp_of_hasCompactSupport hg.1.2.1
  refine ⟨?_, eLpNorm g 2 volume, hm.eLpNorm_lt_top, fun r hr =>
    Adjoint.freeAdjoint_le hg.1.1.continuous h t (sub_nonneg.mpr hr.2.le)
      (by norm_num) (by finiteness)⟩
  intro f hf
  exact (hf.aestronglyMeasurable.comp_snd.inner (𝕜 := ℝ)
    (measurable_free hh hg.1.1.continuous t).aestronglyMeasurable).integral_prod_right'

theorem adjoint_samples (hK : Body K) (hw : Window K T) (hm : AdjointMeasurable K T)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h) (hst : s < t)
    (hg : SmoothTest (exterior K a) g) (hd : ∀ y, divV g y = 0) :
    Samples (fun r => adjointExt K T a h t (t-r) g) s t volume := by
  have hg' := Geometry.datum_of_smoothTest hg hd
  obtain ⟨C, hc, hC⟩ := velocity_bound hw (sub_pos.mpr hst) (by norm_num) (by finiteness)
    ha hh hg'.1 hg'.2 t
  refine ⟨?_, C, hc, ?_⟩
  · intro f hf
    simp only [adjointExt, sub_sub_cancel, dot_indicator_right (measurable_exterior hK a)]
    exact (hm a ha h hh t g hg hd f (hf.restrict _)).mono_measure
      (Measure.restrict_mono Ioo_subset_Iio_self le_rfl)
  · intro r hr
    rw [Adjoint.norm_adjointExt hK, sub_sub_cancel]
    exact (hC r ⟨sub_pos.mpr hr.2, sub_le_sub_left hr.1.le _⟩).2

theorem Samples.mem (hu : Samples U s t μ) {r : ℝ} (hr : r ∈ Ioo s t) :
    MemLp (U r) 2 volume := by
  obtain ⟨C,hc,hC⟩ := hu.bound
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hC r hr).trans_lt hc)

theorem Samples.integrable_dot [IsFiniteMeasure (μ.restrict (Ioo s t))]
    (hu : Samples U s t μ) (hf : MemLp f 2 volume) :
    Integrable (fun r => dot f (U r)) (μ.restrict (Ioo s t)) := by
  obtain ⟨C, hc, hC⟩ := hu.bound
  refine Integrable.of_bound (hu.meas f hf) ((eLpNorm f 2 volume).toReal * C.toReal) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (norm_dot_le hf (hu.mem hr)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hc.ne (hC r hr)) ENNReal.toReal_nonneg)

/-- Pair the two fixed spatial derivatives separately, then insert the
bounded, measurable time coefficients by multiplication. -/
theorem Samples.integrable_source (hu : Samples U s t volume) (hE : Lift E)
    (hp : P.Admissible) :
    Integrable (fun r => dot (source P E r) (U r)) (volume.restrict (Ioo s t)) := by
  have hh := speed hp
  have hb (r : ℝ) : ‖P.h r‖ ≤ 1 := by rw [Real.norm_of_nonneg (hh.2 r).1]; exact (hh.2 r).2
  have hb' (r : ℝ) : ‖P.h r ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hb r)
  have hi := ((hu.integrable_dot (dx_memLp hE)).bdd_mul
    (hh.1.pow_const 2).aestronglyMeasurable (ae_of_all _ hb')).const_mul P.lam
  have hj := ((hu.integrable_dot (lap_memLp hE)).bdd_mul
    hh.1.aestronglyMeasurable (ae_of_all _ hb)).const_mul P.lam
  refine (hi.sub hj).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [source, dot_sub_left
    (integrable_inner ((dx_memLp (p := 2) hE).const_smul _) (hu.mem hr))
    (integrable_inner ((lap_memLp (p := 2) hE).const_smul _) (hu.mem hr)),
    dot_smul_left, dot_smul_left, mul_assoc, mul_assoc]
  rfl

theorem integrable_free_stieltjes (hE : Lift E) (hp : P.Admissible) (hg : test g) (s t : ℝ) :
    Integrable (fun r => dot (P.lam • E) (freeAdjoint P.h t (t-r) g))
      (P.h.measure.restrict (Ioo s t)) := by
  have : IsFiniteMeasure (P.h.measure.restrict (Ioo s t)) := by
    rw [isFiniteMeasure_restrict, StieltjesFunction.measure_Ioo]
    exact ENNReal.ofReal_ne_top
  exact (free_samples (speed hp) hg s t P.h.measure).integrable_dot
    ((lift_memLp hE).const_smul _)

end Finn.Tested
