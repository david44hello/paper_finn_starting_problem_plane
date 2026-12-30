-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationVector

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation

namespace Oseen

/-! Gaussian moments for the regularized inverse curl. The parameter
s runs from zero to 1/(4τ). All three moments are finite, including at
the spatial origin. -/

def moment (k : ℕ) (τ r : ℝ) :=
  ∫ s in Ioc (0:ℝ) (1/(4*τ)), s^k * Real.exp (-(r^2*s))

variable {τ r : ℝ} {k : ℕ}

theorem moment_integrable (k : ℕ) (τ r : ℝ) :
    IntegrableOn (fun s => s^k * Real.exp (-(r^2*s))) (Ioc (0:ℝ) (1/(4*τ))) :=
  (show Continuous (fun s => s^k * Real.exp (-(r^2*s))) by fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem moment_nonneg (k : ℕ) (τ r : ℝ) : 0 ≤ moment k τ r :=
  setIntegral_nonneg measurableSet_Ioc fun _ hs =>
    mul_nonneg (pow_nonneg hs.1.le _) (Real.exp_pos _).le

private theorem finite_bound (ht : 0 < τ) (k : ℕ) (r : ℝ) :
    moment k τ r ≤ (1/(4*τ))^(k+1) := by
  let a := 1/(4*τ)
  have ha : 0 ≤ a := by unfold a; positivity
  calc
    _ ≤ ∫ _ in Ioc (0:ℝ) a, a^k := by
      refine setIntegral_mono_on (moment_integrable k τ r) integrableOn_const
        measurableSet_Ioc fun s hs => ?_
      exact (mul_le_of_le_one_right (pow_nonneg hs.1.le _) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hs.1.le)))).trans
          (pow_le_pow_left₀ hs.1.le hs.2 k)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le ha, sub_zero, smul_eq_mul,
        mul_comm, ← pow_succ]

private theorem full_bound (hr : 0 < r) (k : ℕ) (τ : ℝ) :
    moment k τ r ≤ (1/r^2)^(k+1) * (Nat.factorial k : ℝ) := by
  have hi : (∫ s in Ioi (0:ℝ), s^k * Real.exp (-(r^2*s))) =
      (1/r^2)^(k+1) * (Nat.factorial k : ℝ) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (by positivity : (0:ℝ) < k+1) (by positivity : 0 < r^2)
    rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ,
      Real.rpow_natCast] at h
    simpa only [Real.rpow_natCast] using h
  have hm : IntegrableOn (fun s => s^k * Real.exp (-(r^2*s))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (hi.trans_ne (by positivity))
  rw [← hi]
  refine setIntegral_mono_set hm ?_ (ae_of_all _ fun _ h => h.1)
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs =>
    mul_nonneg (pow_nonneg (mem_Ioi.mp hs).le _) (Real.exp_pos _).le

/-- Uniform across the two parabolic scales, with an explicit power for
each derivative order. -/
theorem moment_le (ht : 0 < τ) (hr : 0 ≤ r) (hk : k ≤ 2) :
    moment k τ r ≤ 2 * (4 / (r + Real.sqrt τ)^2)^(k+1) := by
  have hb : 0 < r + Real.sqrt τ := by positivity
  rcases le_total r (Real.sqrt τ) with h | h
  · have he : 1/(4*τ) ≤ 4 / (r + Real.sqrt τ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sq_sqrt ht.le,
        pow_le_pow_left₀ hb.le (show r + Real.sqrt τ ≤ 2 * Real.sqrt τ by linarith) 2]
    exact (finite_bound ht k r).trans ((pow_le_pow_left₀ (by positivity) he _).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hp := (Real.sqrt_pos.mpr ht).trans_le h
  have he : 1/r^2 ≤ 4 / (r + Real.sqrt τ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hb.le (show r + Real.sqrt τ ≤ 2 * r by linarith) 2]
  have hf : (Nat.factorial k : ℝ) ≤ 2 := by
    interval_cases k <;> norm_num [Nat.factorial]
  rw [mul_comm 2]
  exact (full_bound hp k τ).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) he _) hf (by positivity) (by positivity))

end Oseen
end Finn.Representation
