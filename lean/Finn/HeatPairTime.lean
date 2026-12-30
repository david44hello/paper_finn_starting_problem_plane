-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HeatPairSpec

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.HeatPair

open Vorticity FreeLift Adjoint

variable {s t u r : ℝ} {h : Speed} {M R : ℝ → Scalar}

/-- The sign is reversed because the spatial profile solves the equation
with positive transport on the right hand side. -/
def K (h : Speed) (t r : ℝ) : Scalar :=
  kernel (t-r) (displacement (-h) t r) 0

def K' (h : Speed) (t r : ℝ) : Scalar := rate (-h) t r 0

def rhs (h : Speed) (M R : ℝ → Scalar) (r : ℝ) : Scalar :=
  fun x => Δs (M r) x + h r * Dx 0 (M r) x + R r x

theorem K_eq (h : Speed) (t r : ℝ) (x : Plane) :
    K h t r x = heatDensity (t-r) (x - (displacement h t r, 0)) := by
  have hd : displacement (-h) t r = -displacement h t r := by
    simp [displacement, intervalIntegral.integral_neg]
  have he : ((-displacement h t r, 0) : Plane) = -(displacement h t r, 0) := by ext <;> simp
  rw [K, kernel, hd, sub_zero, he, sub_eq_add_neg x]

theorem Joint.mono {F : ℝ → Scalar} (hf : Joint s t F) (hu : u ≤ t) : Joint s u F :=
  AEStronglyMeasurable.mono_measure hf
    (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hu) le_rfl) le_rfl)

theorem Data.joint_rhs (D : Data s t h M R) : Joint s t (rhs h M R) := by
  have hh : Measurable (fun p : ℝ × Plane => h p.1) := D.cont_h.measurable.comp measurable_fst
  exact (((D.joint_dxx 0 0).add (D.joint_dxx 1 1)).add
    (hh.aestronglyMeasurable.mul (D.joint_dx 0))).add D.joint_R

theorem Data.rhs_bound (D : Data s t h M R) :
    ∃ k : ℝ → ℝ, IntegrableOn k (Ioo s t) ∧
      ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ x, |rhs h M R r x| ≤ k r := by
  obtain ⟨C, hC⟩ := D.bound
  obtain ⟨k, hk, hb⟩ := D.force
  refine ⟨fun r => (C+C+C) + k r, (integrable_const _).add hk, ?_⟩
  filter_upwards [hb, ae_restrict_mem measurableSet_Ioo] with r hr hr' x
  obtain ⟨_, hd, hdd⟩ := hC r (Ioo_subset_Icc_self hr') x
  refine (abs_add_le _ _).trans (add_le_add ?_ (hr x))
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hdd 0 0) (hdd 1 1))) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (D.bound_h r)).trans (hd 0)

theorem Data.rhs_time (D : Data s t h M R) :
    ∀ᵐ x, IntegrableOn (fun r => rhs h M R r x) (Ioo s t) := by
  obtain ⟨k, hk, hb⟩ := D.rhs_bound
  filter_upwards [AEStronglyMeasurable.prodMk_right D.joint_rhs] with x hx
  refine hk.mono' hx ?_
  filter_upwards [hb] with r hr
  exact (Real.norm_eq_abs _).trans_le (hr x)

private theorem ac_primitive {f g : ℝ → ℝ} (hsu : s ≤ u)
    (hg : IntervalIntegrable g volume s u)
    (he : ∀ r ∈ Icc s u, f r - f s = ∫ q in s..r, g q) :
    AbsolutelyContinuousOnInterval f s u := by
  have hc : AbsolutelyContinuousOnInterval (fun _ => f s) s u :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  refine ((hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).fun_add hc).congr ?_
  rw [uIcc_of_le hsu]
  intro r hr
  exact (eq_sub_iff_add_eq.mp (he r hr).symm)

private theorem time_product {f g w v : ℝ → ℝ} (hsu : s ≤ u)
    (hg : IntegrableOn g (Ioo s u))
    (he : ∀ r ∈ Icc s u, f r - f s = ∫ q in Ioo s r, g q)
    (hv : ContinuousOn v (Icc s u))
    (hw : ∀ r ∈ Icc s u, HasDerivAt w (v r) r) :
    (∫ r in Ioo s u, v r * f r + w r * g r) = w u * f u - w s * f s := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hsu).mpr hg
  have he' (r) (hr : r ∈ Icc s u) : f r - f s = ∫ q in s..r, g q := by
    rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo, he r hr]
  have hac := ac_primitive hsu hi he'
  have hwac : AbsolutelyContinuousOnInterval w s u := by
    apply ac_primitive hsu (hv.intervalIntegrable_of_Icc hsu)
    intro r hr
    have hs : Icc s r ⊆ Icc s u := Icc_subset_Icc_right hr.2
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      ((hv.mono hs).intervalIntegrable_of_Icc hr.1)
    rw [uIcc_of_le hr.1]
    exact fun y hy => hw y (hs hy)
  have hprod := hwac.integral_deriv_mul_eq_sub hac
  rw [intervalIntegral.integral_of_le hsu, integral_Ioc_eq_integral_Ioo] at hprod
  refine (integral_congr_ae ?_).trans hprod
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with r hd hr
  have hr' := Ioo_subset_Icc_self hr
  have hf : HasDerivAt f (g r) r := by
    refine ((hd (by rwa [uIcc_of_le hsu]) s left_mem_uIcc).add_const (f s)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
    exact (sub_eq_iff_eq_add.mp (he' q (Ioo_subset_Icc_self hq)))
  rw [hf.deriv, (hw r hr').deriv]

private theorem cont_rate {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    ContinuousOn (fun p : ℝ × Plane => rate g t p.1 0 p.2) (Iio t ×ˢ univ) := by
  have hd := continuous_displacement hg t
  have hq : ∀ x : Plane, radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
    fun _ => Real.sq_sqrt (by positivity)
  simp only [rate, kernel, heatDensity, hq]
  intro p hp
  have hpos : 0 < t - p.1 := sub_pos.mpr hp.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem cont_K' (hh : Continuous h) (t : ℝ) :
    ContinuousOn (Function.uncurry (K' h t)) (Iio t ×ˢ univ) :=
  cont_rate (g := -h) hh.neg t

private theorem deriv_K (hh : Continuous h) (hrt : r < t) (x : Plane) :
    HasDerivAt (fun q => K h t q x) (K' h t r x) r :=
  deriv_kernel (h := -h) hh.neg hrt 0 x

private theorem cont_time {G : ℝ → Scalar}
    (hcG : ContinuousOn (Function.uncurry G) (Iio t ×ˢ univ))
    (s : ℝ) (hut : u < t) (x : Plane) :
    ContinuousOn (fun r => G r x) (Icc s u) := by
  have hc : Continuous (fun r : ℝ => (r, x)) := continuous_id.prodMk continuous_const
  have hm : MapsTo (fun r : ℝ => (r, x)) (Icc s u) (Iio t ×ˢ univ) :=
    fun _ hr => ⟨hr.2.trans_lt hut, mem_univ _⟩
  change ContinuousOn (Function.uncurry G ∘ (fun r : ℝ => (r, x))) (Icc s u)
  exact hcG.comp hc.continuousOn hm

private theorem Data.time_at (D : Data s t h M R) (hsu : s ≤ u) (hut : u < t) (x : Plane)
    (hx : IntegrableOn (fun r => rhs h M R r x) (Ioo s t)) :
    (∫ r in Ioo s u, K' h t r x * M r x + K h t r x * rhs h M R r x) =
      K h t u x * M u x - K h t s x * M s x := by
  exact time_product (f := fun r => M r x) (g := fun r => rhs h M R r x)
    (w := fun r => K h t r x) (v := fun r => K' h t r x)
    hsu (hx.mono_set (Ioo_subset_Ioo_right hut.le))
    (fun r hr => D.eqn s r le_rfl hr.1 (hr.2.trans hut.le) x)
    (cont_time (cont_K' D.cont_h t) s hut x)
    (fun _ hr => deriv_K D.cont_h (hr.2.trans_lt hut) x)

theorem Data.time (D : Data s t h M R) (hsu : s ≤ u) (hut : u < t) :
    ∀ᵐ x, (∫ r in Ioo s u, K' h t r x * M r x + K h t r x * rhs h M R r x) =
      K h t u x * M u x - K h t s x * M s x :=
  D.rhs_time.mono (fun x hx => D.time_at hsu hut x hx)

end Finn.HeatPair
