-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DirichletBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Dirichlet

open Finn.Geometry Vorticity

/-! Quantitative testing theorem for a smooth field solving the stationary
equation outside a fixed disk. A compact change to the stream or the
pressure only contributes the fixed integral of the residual against the
uncut velocity. -/

variable {ψ η g p : Scalar} {u : Field} {R M B : ℝ}

def gradSize (g : Scalar) : Scalar := fun x => matrixSize (grad (streamVelocity g) x)

def squareVel (ψ : Scalar) : Scalar := fun x => ‖streamVelocity ψ x‖ ^ 2

def defect (ψ p : Scalar) : ℝ :=
  ∫ x, inner ℝ (residual (streamVelocity ψ) p x) (streamVelocity ψ x)

theorem grad_mem (hu : SmoothTest univ u) : MemLp (grad u) 2 volume :=
  memLp_pi_iff.mpr fun i => (test_Dx hu i).1.continuous.memLp_of_hasCompactSupport
    (test_Dx hu i).2.1

theorem gradSize_mem (hg : SmoothTest univ g) : MemLp (gradSize g) 2 volume :=
  Window.matrix_memLp (grad_mem (smoothTest_streamVelocity hg))

theorem gradSize_norm (hg : SmoothTest univ g) :
    lpNorm (gradSize g) 2 volume = lpNorm (Δs g) 2 volume := by
  have he : lpNorm (gradSize g) 2 volume ^ 2 = lpNorm (Δs g) 2 volume ^ 2 := by
    rw [norm_two_sq (gradSize_mem hg), norm_two_sq (test_two (test_lap hg))]
    exact gradient_square hg
  exact (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp he

theorem grad_le (hg : SmoothTest univ g) :
    eLpNorm (grad (streamVelocity g)) 2 volume ≤ ENNReal.ofReal (lpNorm (Δs g) 2 volume) := by
  rw [← gradSize_norm hg, ofReal_lpNorm (gradSize_mem hg)]
  apply eLpNorm_mono_real (grad_mem (smoothTest_streamVelocity hg)).aestronglyMeasurable
  intro x
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ gradSize g x from Real.sqrt_nonneg _)).mpr
  intro i
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => ‖grad (streamVelocity g) x j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))

theorem squareVel_mem (hu : MemLp (streamVelocity ψ) 4 volume) :
    MemLp (squareVel ψ) 2 volume := by
  refine (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.norm.pow 2)).mpr ?_
  simpa only [Pi.pow_apply, ← pow_mul, show 2 * 2 = (4:ℕ) by decide] using (l4_int hu)

theorem nonlinear_bound (hu : MemLp (streamVelocity ψ) 4 volume) (hg : SmoothTest univ g) :
    ‖∫ x, pair (tensor (streamVelocity ψ) (streamVelocity ψ) x)
      (grad (streamVelocity g) x)‖ ≤ lpNorm (squareVel ψ) 2 volume * lpNorm (Δs g) 2 volume := by
  rw [← gradSize_norm hg]
  refine cauchy (squareVel_mem hu) (gradSize_mem hg) fun x => (Window.pair_le _ _).trans ?_
  rw [matrixSize_tensor, ← sq, squareVel, gradSize, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ matrixSize _ from Real.sqrt_nonneg _)]

theorem Cut.grad_bound (h : Cut η R B) (hψ : ContDiff ℝ ∞ ψ) :
    lpNorm (Δs (η^4 * ψ)) 2 volume ≤
      lpNorm (mainTerm η ψ) 2 volume + lpNorm (remainder η ψ) 2 volume := by
  have hm := test_two (h.main hψ)
  have he := test_two (h.err hψ)
  refine le_trans ?_ (lpNorm_add_le (g := remainder η ψ) hm (by norm_num))
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  apply ENNReal.toReal_mono (hm.add he).eLpNorm_ne_top
  refine eLpNorm_mono (test_two (test_lap (h.product hψ))).aestronglyMeasurable ?_
  intro x
  rw [lap_expand h.smooth hψ, Pi.mul_apply, Pi.pow_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.power_le x)

theorem Cut.coercive (h : Cut η R B) (hψ : ContDiff ℝ ∞ ψ) :
    lpNorm (mainTerm η ψ) 2 volume ^ 2 -
        lpNorm (mainTerm η ψ) 2 volume * lpNorm (remainder η ψ) 2 volume ≤
      ∫ x, Δs ψ x * Δs (η^4 * ψ) x := by
  have hm := h.main hψ
  have he := h.err hψ
  have hcross := cauchy (a := fun x => mainTerm η ψ x * remainder η ψ x)
    (test_two hm) (test_two he) (fun x => (norm_mul _ _).le)
  have hid (x : Plane) : Δs ψ x * Δs (η^4 * ψ) x =
      (mainTerm η ψ x)^2 + mainTerm η ψ x * remainder η ψ x := by
    rw [lap_expand h.smooth hψ]
    simp only [mainTerm, Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
    ring
  have hi := (memLp_two_iff_integrable_sq (test_two hm).aestronglyMeasurable).mp (test_two hm)
  simp_rw [hid]
  rw [integral_add hi (int_mul hm.1.continuous he), norm_two_sq (test_two hm)]
  rw [Real.norm_eq_abs] at hcross
  linarith [(abs_le.mp hcross).1]

theorem stream_congr {f g : Scalar} {x : Plane} (he : f =ᶠ[𝓝 x] g) :
    streamVelocity f =ᶠ[𝓝 x] streamVelocity g := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  change f =ᶠ[𝓝 y] g at hy
  simp [streamVelocity, Dx, hy.fderiv_eq]

def Supported (ψ p : Scalar) : Prop :=
  ∀ x, 2 < radius x → residual (streamVelocity ψ) p x = 0

theorem defect_int (hψ : ContDiff ℝ ∞ ψ) (hp : ContDiff ℝ ∞ p) (hs : Supported ψ p) :
    Integrable (fun x => inner ℝ (residual (streamVelocity ψ) p x) (streamVelocity ψ x)) :=
  ((continuous_residual (smooth_streamVelocity hψ) hp).inner
    (smooth_streamVelocity hψ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedDisk 2) (fun x hx => by
        simp [hs x (lt_of_not_ge hx)]))

theorem Cut.equation (h : Cut η R B) (hr : 2 < R) (hψ : ContDiff ℝ ∞ ψ)
    (hp : ContDiff ℝ ∞ p) (hs : Supported ψ p) :
    (∫ x, Δs ψ x * Δs (η^4 * ψ) x) = defect ψ p +
    (∫ y, transport (η^4) ψ y) +
    ∫ x, pair (tensor (streamVelocity ψ) (streamVelocity ψ) x)
      (grad (streamVelocity (η^4 * ψ)) x) := by
  have he : (∫ x, inner ℝ (residual (streamVelocity ψ) p x)
      (streamVelocity (η^4 * ψ) x)) = defect ψ p := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    rcases lt_or_ge 2 (radius x) with hx | hx
    · simp [hs x hx]
    · simp only [(stream_congr (h.agree ψ (lt_of_le_of_lt hx hr))).eq_of_nhds]
  rw [test_equation hψ hp (h.product hψ), drift_cancel (h.power (by decide : 0 < 4)) hψ] at he
  linarith

/-- The constants on the right are independent of R. No absorption of D
has taken place. -/
theorem Cut.energy (h : Cut η R B) (hr : 2 < R) (hb : 0 ≤ B) (hψ : ContDiff ℝ ∞ ψ)
    (hp : ContDiff ℝ ∞ p) (hs : Supported ψ p) (hu : MemLp (streamVelocity ψ) 4 volume)
    (hg : ∀ y, ‖ψ y‖ ≤ M * Real.sqrt ‖y‖) :
    let D := lpNorm (mainTerm η ψ) 2 volume
    let Q := Real.sqrt ((4*B)^2 * mass ψ M)
    let N := lpNorm (squareVel ψ) 2 volume
    D^2 ≤ |defect ψ p| + 3*B*mass ψ M + N*(D+Q) + D*Q ∧
    eLpNorm (grad (streamVelocity (η^4 * ψ))) 2 volume ≤ ENNReal.ofReal (D+Q) := by
  have hr' : 0 < R := by linarith
  have hQ : lpNorm (remainder η ψ) 2 volume ≤ Real.sqrt ((4*B)^2 * mass ψ M) :=
    Real.le_sqrt_of_sq_le ((h.remainder_sq hr' hb hψ hu hg).trans
      (div_le_self (mul_nonneg (sq_nonneg _) mass_nonneg) (by linarith)))
  have hd := (h.grad_bound hψ).trans (add_le_add le_rfl hQ)
  refine ⟨?_, (grad_le (h.product hψ)).trans (ENNReal.ofReal_le_ofReal hd)⟩
  have hc := h.coercive hψ
  rw [h.equation hr hψ hp hs] at hc
  have ht := h.drift hr' hb hψ hu hg
  have hn := (nonlinear_bound hu (h.product hψ)).trans
    (mul_le_mul_of_nonneg_left hd lpNorm_nonneg)
  rw [Real.norm_eq_abs] at ht hn
  linarith only [hc, (abs_le.mp ht).2, (abs_le.mp hn).2, le_abs_self (defect ψ p),
    mul_le_mul_of_nonneg_left hQ (lpNorm_nonneg (f := mainTerm η ψ) (p := 2) (μ := volume))]

end Finn.Dirichlet
