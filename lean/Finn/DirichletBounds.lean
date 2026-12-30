-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DirichletError

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Dirichlet

open Finn.Geometry Vorticity

/-! The two local L² estimates of Section 5 combined into a single
majorant. Its square has mass O(R), so the transport costs O(1) and
the Laplacian commutator costs O(R^(-1/2)) in L². -/

variable {ψ η f g : Scalar} {R B M : ℝ}

theorem norm_two_sq (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∫ x, f x ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num [Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow, sq_abs,
    Real.sq_sqrt (show 0 ≤ ∫ x, f x ^ 2 from integral_nonneg fun _ => sq_nonneg _)]

theorem cauchy {a : Scalar} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (ha : ∀ x, ‖a x‖ ≤ ‖f x‖ * ‖g x‖) :
    ‖∫ x, a x‖ ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  have h := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr (by norm_num))
    (f := f) (g := g) (μ := volume) (by simpa using hf) (by simpa using hg)
  refine (norm_integral_le_of_norm_le (hf.norm.integrable_mul hg.norm) (ae_of_all _ ha)).trans ?_
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div, Pi.mul_apply] using h

theorem test_two (hf : SmoothTest univ f) : MemLp f 2 volume :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2.1

theorem l4_int {u : Field} (hu : MemLp u 4 volume) : Integrable (fun x => ‖u x‖^4) :=
  MemLp.integrable_norm_pow (p := 4) hu (by decide)

theorem disk_area (hr : 0 < R) : volume.real (disk (2 * R)) ≤ 16 * R^2 := by
  refine (ENNReal.toReal_mono (by finiteness) (Compact.volume_disk_le (2*R))).trans_eq ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  ring

def mass (ψ : Scalar) (M : ℝ) : ℝ :=
  (∫ x, ‖streamVelocity ψ x‖^4) + 16 * (1 + 4*M^2)

theorem mass_nonneg : 0 ≤ mass ψ M :=
  add_nonneg (integral_nonneg fun _ => by positivity) (by positivity)

theorem envelope_sq (hr : 0 < R) (hg : ∀ y, ‖ψ y‖ ≤ M * Real.sqrt ‖y‖)
    {x : Plane} (hx : x ∈ disk (2*R)) :
    envelope ψ R x ^ 2 ≤ R * ‖streamVelocity ψ x‖^4 + (1 + 4*M^2) / R := by
  have hm : ‖ψ x‖^2 ≤ 2 * M^2 * R := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hg x) 2).trans ?_
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have h := (norm_le_radius x).trans (show radius x ≤ 2*R from le_of_lt hx)
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg M)]
  have ha : (‖ψ x‖ / R)^2 ≤ 2*M^2/R := by
    rw [div_pow]
    field_simp
    linarith only [hm]
  have hb : 2 * ‖streamVelocity ψ x‖^2 ≤ R * ‖streamVelocity ψ x‖^4 + 1/R := by
    field_simp
    nlinarith only [sq_nonneg (R * ‖streamVelocity ψ x‖^2 - 1)]
  unfold envelope
  rw [add_div]
  have hs := sq_nonneg (‖streamVelocity ψ x‖ - ‖ψ x‖/R)
  simp only [div_eq_mul_inv] at ha hb hs ⊢
  linarith only [ha, hb, hs]

theorem envelope_int (hψ : ContDiff ℝ ∞ ψ) (R : ℝ) :
    Integrable (fun y => envelope ψ R y ^ 2) (dx (disk (2*R))) := by
  have hc : Continuous (fun y => envelope ψ R y ^ 2) :=
    ((smooth_streamVelocity hψ).continuous.norm.add (hψ.continuous.norm.div_const _)).pow _
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedDisk (2*R))).mono_set
    (fun x hx => show radius x ≤ 2*R from le_of_lt hx)

theorem envelope_mass (hr : 0 < R) (hψ : ContDiff ℝ ∞ ψ) (hu : MemLp (streamVelocity ψ) 4 volume)
    (hg : ∀ y, ‖ψ y‖ ≤ M * Real.sqrt ‖y‖) :
    (∫ y, envelope ψ R y ^ 2 ∂dx (disk (2*R))) ≤ R * mass ψ M := by
  have : IsFiniteMeasure (dx (disk (2*R))) := by
    constructor
    rw [dx, Measure.restrict_apply_univ]
    exact (Compact.volume_disk_le _).trans_lt (by finiteness)
  have hi : Integrable (fun y => ‖streamVelocity ψ y‖^4) (dx (disk (2*R))) :=
    (l4_int hu).restrict (s := disk (2*R))
  have hc := integrable_const (μ := dx (disk (2*R))) ((1 + 4*M^2) / R)
  have he := integral_mono_ae (envelope_int hψ R) ((hi.const_mul R).fun_add hc)
    ((ae_restrict_mem (μ := volume) (show MeasurableSet (disk (2*R)) from
      (isOpen_lt continuous_radius continuous_const).measurableSet)).mono
        fun _ hy => envelope_sq hr hg hy)
  rw [integral_add (hi.const_mul R) hc, integral_const_mul, integral_const, smul_eq_mul,
    dx, Measure.real, Measure.restrict_apply_univ] at he
  have hm := integral_mono_measure (Measure.restrict_le_self (s := disk (2*R)) (μ := volume))
    (ae_of_all _ fun x => show 0 ≤ ‖streamVelocity ψ x‖^4 by positivity) (l4_int hu)
  refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left hm hr.le)
    (mul_le_mul_of_nonneg_right (disk_area hr) (by positivity : 0 ≤ (1+4*M^2)/R))).trans_eq ?_)
  unfold mass
  field_simp

/-- Uniform drift bound after cancellation. -/
theorem Cut.drift (h : Cut η R B) (hr : 0 < R) (hb : 0 ≤ B)
    (hψ : ContDiff ℝ ∞ ψ) (hu : MemLp (streamVelocity ψ) 4 volume)
    (hg : ∀ y, ‖ψ y‖ ≤ M * Real.sqrt ‖y‖) :
    ‖∫ y, transport (η^4) ψ y‖ ≤ 3 * B * mass ψ M := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := disk (2*R)) (fun x hx => transport_out h hψ (mt (@h.support x) hx))]
  refine (norm_integral_le_of_norm_le ((envelope_int hψ R).const_mul (3*B/R))
    (ae_of_all _ (h.transport_bound hψ hr hb))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (envelope_mass hr hψ hu hg)
    (by positivity : 0 ≤ 3*B/R)).trans_eq ?_
  field_simp

theorem Cut.remainder_sq (h : Cut η R B) (hr : 0 < R) (hb : 0 ≤ B)
    (hψ : ContDiff ℝ ∞ ψ) (hu : MemLp (streamVelocity ψ) 4 volume)
    (hg : ∀ y, ‖ψ y‖ ≤ M * Real.sqrt ‖y‖) :
    lpNorm (remainder η ψ) 2 volume ^ 2 ≤ (4*B)^2 * mass ψ M / R := by
  have hi := (memLp_two_iff_integrable_sq (test_two (h.err hψ)).aestronglyMeasurable).mp (test_two (h.err hψ))
  rw [norm_two_sq (test_two (h.err hψ)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk (2*R)) (fun x hx => by
      simp [remainder_out (mt (@h.support x) hx)])]
  have he (x : Plane) : remainder η ψ x ^ 2 ≤ (4*B/R)^2 * envelope ψ R x ^ 2 := by
    simpa only [mul_pow, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (h.remainder_bound hr hb ψ x) 2
  refine (integral_mono hi.restrict ((envelope_int hψ R).const_mul ((4*B/R)^2)) he).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (envelope_mass hr hψ hu hg) (sq_nonneg _)).trans_eq ?_
  field_simp

end Finn.Dirichlet
