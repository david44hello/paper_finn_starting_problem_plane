-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SmoothingWindow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Smoothing

variable {K : Set Plane} {T : Evolution} {E : Field} {Q : Trajectory}
  {k r s t : ℝ} {p : ℝ≥0∞}

def gain (k r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (k ^ (exponent r + 1) / (exponent r + 1))

theorem gain_eight : gain 1 8 = ENNReal.ofReal (24/7) := by
  norm_num [gain, exponent]

def derivatives (E : Field) (p : ℝ≥0∞) :=
  eLpNorm (Dx 0 E) p volume + eLpNorm (lap E) p volume

theorem smul_le (hq : Q.Solution K T E) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (f : Field) (p : ℝ≥0∞) (μ : Measure Plane) :
    eLpNorm ((Q.lam * c) • f) p μ ≤ eLpNorm f p μ * ENNReal.ofReal Q.lam := by
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg hq.2.1.1 hc.1), mul_comm]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hq.2.1.1 hc.2)) _

theorem source_le (hq : Q.Solution K T E) (hp : 1 ≤ p) (u : ℝ) :
    eLpNorm (Weak.source Q E u) p volume ≤ derivatives E p * ENNReal.ofReal Q.lam := by
  have hh := Weak.drive_bounds hq.2.2.1 u
  have hh' : Q.h u ^ 2 ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ hh.1 hh.2⟩
  rw [derivatives, add_mul]
  exact (eLpNorm_sub_le hp).trans (add_le_add (smul_le hq hh' _ _ _) (smul_le hq hh _ _ _))

theorem one_le (hr : 4 ≤ r) : 1 ≤ ENNReal.ofReal r := by
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ r by linarith)

namespace Bounds

variable (b : Bounds K T k r)

/-- The contribution of F alone. In particular, this tends to zero with Z
uniformly over all lags in (0,k], including for r = 4 and r = 6. -/
theorem stress_integrated (hr : 4 ≤ r) (hq : Q.Solution K T E)
    (ht : t ∈ Q.I) (hst : t-s ∈ Ioc 0 k) :
    (∫⁻ u in Ioo s t, eLpNorm (T.divergence Q.a Q.h t u (Q.F u))
      (ENNReal.ofReal r) (dx (exterior K Q.a))) ≤ gain k r * (b.B * Q.Z K) := by
  have hb := b.bfin
  have hz := hq.2.2.2.2.2.2.2.1
  refine (lintegral_mono_ae (b.stress hq t ht s hst)).trans ?_
  rw [lintegral_mul_const' _ _ (by finiteness), stress_integral hr (sub_pos.mp hst.1)]
  apply mul_le_mul_left
  have he : 0 < exponent r + 1 := by linarith [exponent_gt hr]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hst.1.le hst.2 he.le) he.le)

/-- The constant is uniform in the body scale, drive, trajectory and times. -/
def constant (E : Field) : ℝ≥0∞ :=
  gain k r * b.B + b.D * derivatives E (ENNReal.ofReal r) * ENNReal.ofReal k +
    b.D * eLpNorm E (ENNReal.ofReal r) volume

theorem constant_lt_top (hE : Lift E) : b.constant E < ⊤ := by
  have hb := b.bfin
  have hd := b.dfin
  have h₁ := (Tested.dx_memLp (p := ENNReal.ofReal r) hE).eLpNorm_lt_top
  have h₂ := (Tested.lap_memLp (p := ENNReal.ofReal r) hE).eLpNorm_lt_top
  have h₃ := (Tested.lift_memLp (p := ENNReal.ofReal r) hE).eLpNorm_lt_top
  unfold constant derivatives gain
  finiteness

/-- Both terms in the bracket of (9), integrated against their own measures.
No time measurability of an operator norm or of the chosen representatives
of the propagated fields is required for the upper bound. -/
theorem integrated (hr : 4 ≤ r) (hE : Lift E) (hq : Q.Solution K T E)
    (ht : t ∈ Q.I) (hst : t-s ∈ Ioc 0 k) :
    (∫⁻ u in Ioo s t, eLpNorm (T.divergence Q.a Q.h t u (Q.F u) +
      T.projected Q.a Q.h t u (Weak.source Q E u)) (ENNReal.ofReal r) (dx (exterior K Q.a))) +
    (∫⁻ u in Ioo s t, eLpNorm (T.projected Q.a Q.h t u (Q.lam • E))
      (ENNReal.ofReal r) (dx (exterior K Q.a)) ∂Q.h.measure) ≤
    b.constant E * (Q.Z K + ENNReal.ofReal Q.lam) := by
  let R := ENNReal.ofReal r
  let L := ENNReal.ofReal Q.lam
  have hdt : (∫⁻ u in Ioo s t, eLpNorm (T.divergence Q.a Q.h t u (Q.F u) +
      T.projected Q.a Q.h t u (Weak.source Q E u)) R (dx (exterior K Q.a))) ≤
      ∫⁻ u in Ioo s t, eLpNorm (T.divergence Q.a Q.h t u (Q.F u)) R (dx (exterior K Q.a)) +
        b.D * (derivatives E R * L) := by
    refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
    refine (eLpNorm_add_le (one_le hr)).trans (add_le_add le_rfl ?_)
    exact (b.projected hq u t (lag hst hu) _ (Tested.source_memLp hE Q u)
      (Tested.source_memLp hE Q u)).trans (mul_le_mul_right (source_le hq (one_le hr) u) _)
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo] at hdt
  have hdh : (∫⁻ u in Ioo s t, eLpNorm (T.projected Q.a Q.h t u (Q.lam • E))
      R (dx (exterior K Q.a)) ∂Q.h.measure) ≤ b.D * (eLpNorm E R volume * L) := by
    refine (setLIntegral_mono' measurableSet_Ioo
      (g := fun _ => b.D * (eLpNorm E R volume * L)) ?_).trans ?_
    · intro u hu
      refine (b.projected hq u t (lag hst hu) _ ((Tested.lift_memLp hE).const_smul _)
        ((Tested.lift_memLp hE).const_smul _)).trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hq.2.1.1, mul_comm (ENNReal.ofReal Q.lam)]
    · rw [setLIntegral_const]
      exact mul_le_of_le_one_right' (drive_mass hq.2.2.1 s t)
  refine (add_le_add hdt hdh).trans ?_
  rw [constant, add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [mul_assoc]
    exact (b.stress_integrated hr hq ht hst).trans
      (mul_le_mul_right (mul_le_mul_right le_self_add _) _)
  · rw [← mul_assoc, mul_right_comm _ L]
    exact mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal hst.2) _) le_add_self
  · rw [← mul_assoc]
    exact mul_le_mul_right le_add_self _

end Bounds

end Finn.Smoothing
