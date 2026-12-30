-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraSolve

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn.DuhamelExchange
open VolterraSolve

/-! The adjoint step in the bounded-time estimates of Section 2.
Pair the two solutions on opposing clocks. Subtracting the contribution
of either Volterra kernel leaves the same integral by Fubini. -/

section Estimates

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : ℝ → ℝ → X →L[ℝ] X} {D : ℝ → ℝ → Y →L[ℝ] Y}
  {d : ℝ → ℝ} {f u : ℝ → X} {g v : ℝ → Y} {L C : ℝ}

private def HalfBound (L : ℝ) (F : ℝ → ℝ≥0∞) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Ioc 0 L, F t ≤ ENNReal.ofReal (M * t ^ (-(1/2:ℝ)))

private theorem solution_bound (hL : 0 < L) (hu : Solution A f u) :
    HalfBound L (fun t => ‖u t‖ₑ) := by
  obtain ⟨M, hM, h⟩ := hu.bound L hL
  refine ⟨M, hM, fun t ht => ?_⟩
  dsimp only
  rw [← ofReal_norm, Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (Real.rpow_pos_of_pos ht.1 _)).mpr (h t ht))

/-- Control the whole absolute integral, before any scalar cancellation. -/
private theorem convolution_bound (hL : 0 < L) (hC : 0 < C) (hK : KernelBound A C)
    (hu : Solution A f u) :
    HalfBound L (fun t => ∫⁻ s in Ioo 0 t, ‖A t s (u s)‖ₑ) := by
  obtain ⟨M, hM, hm⟩ := solution_bound hL hu
  obtain ⟨N, hN, hn⟩ := Window.duhamel_gain hL hC hM
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨N, hN, fun t ht => ?_⟩
  have h := hn 1 (by simp) (fun s => ‖u s‖ₑ) (by simpa using hm) t ht
  rw [mul_one, mul_one] at h
  refine le_trans ?_ (le_add_self.trans h)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts := sub_pos.mpr hs.2
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hK t s hs _)

private theorem finite_pair {F G H : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (hL : 0 < L) (hK : K < ⊤) (hF : HalfBound L F) (hG : HalfBound L G)
    (hH : ∀ t ∈ Ioo 0 L, H t ≤ K * F t * G (L-t)) :
    (∫⁻ t in Ioo 0 L, H t) < ⊤ := by
  obtain ⟨M, hM, hm⟩ := hF
  obtain ⟨N, hN, hn⟩ := hG
  obtain ⟨R, _, hr⟩ := Window.beta_bound (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hk := ENNReal.mul_lt_top (ENNReal.mul_lt_top hK (ENNReal.ofReal_lt_top (r := M)))
    (ENNReal.ofReal_lt_top (r := N))
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hk
    ((hr L hL).trans_lt ENNReal.ofReal_lt_top))
  rw [← lintegral_const_mul' _ _ hk.ne]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine (hH t ht).trans ((mul_le_mul' (mul_le_mul_right (hm t ⟨ht.1, ht.2.le⟩) K)
    (hn (L-t) ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1.le⟩)).trans_eq ?_)
  rw [ENNReal.ofReal_mul hM.le, ENNReal.ofReal_mul hN.le]
  ac_rfl

variable (B : X →L[ℝ] Y →L[ℝ] ℝ)

private theorem pair_meas {α : Type*} [MeasurableSpace α] {a : α → ℝ}
    {x : α → X} {y : α → Y} (ha : Measurable a)
    (hx : StronglyMeasurable x) (hy : StronglyMeasurable y) :
    StronglyMeasurable (fun p => a p * B (x p) (y p)) := by
  have hc : Continuous (fun z : X × Y => B z.1 z.2) := by fun_prop
  exact ha.stronglyMeasurable.mul (hc.comp_stronglyMeasurable (hx.prodMk hy))

private theorem pair_bound (hd1 : ∀ t, |d t| ≤ 1) (t : ℝ) (x : X) (y : Y) :
    ‖d t * B x y‖ₑ ≤ ‖B‖ₑ * ‖x‖ₑ * ‖y‖ₑ := by
  have h : ‖d t‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    simpa using ENNReal.ofReal_le_ofReal (hd1 t)
  rw [eNorm_mul]
  exact (mul_le_of_le_one_left' h).trans (B.le_opENorm₂ x y)

private theorem pair_integrable (hL : 0 < L) (hd : Measurable d) (hd1 : ∀ t, |d t| ≤ 1)
    (hu : Solution A f u) (hv : Solution D g v) :
    IntegrableOn (fun t => d t * B (u t) (v (L-t))) (Ioo 0 L) := by
  refine ⟨(pair_meas B hd hu.meas (hv.meas.comp_measurable
    (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
  exact finite_pair (K := ‖B‖ₑ) hL eNorm_lt_top (solution_bound hL hu)
    (solution_bound hL hv) (fun t _ => pair_bound B hd1 t _ _)

private def cross (A : ℝ → ℝ → X →L[ℝ] X) (d : ℝ → ℝ)
    (u : ℝ → X) (v : ℝ → Y) (L t s : ℝ) : ℝ :=
  if s < t then d t * B (A t s (u s)) (v (L-t)) else 0

private theorem past {t : ℝ} (ht : t ∈ Ioo 0 L) : Iio t ∩ Ioo 0 L = Ioo 0 t := by
  rw [inter_comm, Ioo_inter_Iio, min_eq_right ht.2.le]

private structure System (A : ℝ → ℝ → X →L[ℝ] X) (C : ℝ) (f u : ℝ → X) : Prop where
  pos : 0 < C
  action : Action A
  kernel : KernelBound A C
  sol : Solution A f u

/-- The estimate uses the forward kernel only. After exchanging the order
of integration we can identify the other slices by adjointness. -/
private theorem cross_integrable {E : ℝ} (hL : 0 < L) (hd : Measurable d)
    (hd1 : ∀ t, |d t| ≤ 1) (hu : System A C f u) (hv : System D E g v) :
    Integrable (Function.uncurry (cross B A d u v L))
      ((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo 0 L))) := by
  have hm : StronglyMeasurable (Function.uncurry (cross B A d u v L)) :=
    (pair_meas B (hd.comp measurable_fst) (hu.action.apply hu.sol.meas)
      (hv.sol.meas.comp_measurable (measurable_const.sub measurable_fst))).indicator
        (measurableSet_lt measurable_snd measurable_fst)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  refine finite_pair (K := ‖B‖ₑ) hL eNorm_lt_top
    (convolution_bound hL hu.pos hu.kernel hu.sol) (solution_bound hL hv.sol) fun t ht => ?_
  change (∫⁻ s in Ioo 0 L,
    ‖(Iio t).indicator (fun s => d t * B (A t s (u s)) (v (L-t))) s‖ₑ) ≤ _
  simp only [eNorm_indicator_eq_indicator_eNorm]
  rw [setLIntegral_indicator measurableSet_Iio, past ht,
    ← lintegral_const_mul' _ _ eNorm_ne_top, ← lintegral_mul_const' _ _ eNorm_ne_top]
  exact lintegral_mono fun s => pair_bound B hd1 t _ _

private theorem subtract_solution [CompleteSpace X] (hu : Solution A f u)
    (φ : X →L[ℝ] ℝ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    a * φ (u t) - (∫ s in Ioo 0 t, a * φ (A t s (u s))) = a * φ (f t) := by
  rw [integral_const_mul, φ.integral_comp_comm (hu.integrable t ht),
    hu.eqn t ht, map_add, mul_add, add_sub_cancel_right]

private theorem subtract_forward [CompleteSpace X] (hu : Solution A f u)
    {t : ℝ} (ht : t ∈ Ioo 0 L) :
    d t * B (u t) (v (L-t)) - (∫ s in Ioo 0 L, cross B A d u v L t s) =
      d t * B (f t) (v (L-t)) := by
  change _ - (∫ s in Ioo 0 L,
    (Iio t).indicator (fun s => d t * B (A t s (u s)) (v (L-t))) s) = _
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, past ht]
  exact subtract_solution hu (B.flip (v (L-t))) (d t) ht.1

private theorem reflect {s : ℝ} (hs : s < L) (F : ℝ → ℝ) :
    (∫ t in Ioo s L, F (L-t)) = ∫ r in Ioo 0 (L-s), F r := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_comp_sub_left F, sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hs.le), integral_Ioc_eq_integral_Ioo]

private theorem subtract_reverse [CompleteSpace Y] (hv : Solution D g v)
    (hadj : ∀ s t : ℝ, 0 < s → s < t → t < L → ∀ x y,
      d t * B (A t s x) y = d s * B x (D (L-s) (L-t) y))
    {s : ℝ} (hs : s ∈ Ioo 0 L) :
    d s * B (u s) (v (L-s)) - (∫ t in Ioo 0 L, cross B A d u v L t s) =
      d s * B (u s) (g (L-s)) := by
  have hfuture : Ioi s ∩ Ioo 0 L = Ioo s L := by
    ext t
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs.1.trans h.1, h.2⟩⟩
  change _ - (∫ t in Ioo 0 L,
    (Ioi s).indicator (fun t => d t * B (A t s (u s)) (v (L-t))) t) = _
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hfuture]
  refine Eq.trans ?_ (subtract_solution hv (B (u s)) (d s) (sub_pos.mpr hs.2))
  congr 1
  refine Eq.trans ?_ (reflect hs.2 (fun r => d s * B (u s) (D (L-s) r (v r))))
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => hadj s t hs.1 ht.1 ht.2 _ _

end Estimates

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (B : X →L[ℝ] Y →L[ℝ] ℝ)
  {A : ℝ → ℝ → X →L[ℝ] X} {D : ℝ → ℝ → Y →L[ℝ] Y}
  {d : ℝ → ℝ} {f u : ℝ → X} {g v : ℝ → Y} {L C E : ℝ}
  (hL : 0 < L) (hd : Measurable d) (hd1 : ∀ t, |d t| ≤ 1)
  (hC : 0 < C) (hA : Action A) (hKA : KernelBound A C)
  (hE : 0 < E) (hD : Action D) (hKD : KernelBound D E)

include hL hd hd1 hC hA hKA hE hD hKD in
/-- Weighted adjoint exchange for two Volterra solutions. The hypotheses
on the kernels are symmetric for use with the two evolution laws. The
forward bound alone suffices for Fubini, since the reversed kernel is
used only under the pairing and in the integrable slices supplied by `hv`.
No separate measurability or estimates on the data are required. -/
theorem exchange
    (hu : Solution A f u) (hv : Solution D g v)
    (hadj : ∀ s t : ℝ, 0 < s → s < t → t < L → ∀ x y,
      d t * B (A t s x) y = d s * B x (D (L-s) (L-t) y)) :
    IntegrableOn (fun t => d t * B (u t) (g (L-t))) (Ioo 0 L) ∧
    IntegrableOn (fun s => d s * B (f s) (v (L-s))) (Ioo 0 L) ∧
    (∫ t in Ioo 0 L, d t * B (u t) (g (L-t))) =
      ∫ s in Ioo 0 L, d s * B (f s) (v (L-s)) := by
  have hp := pair_integrable B hL hd hd1 hu hv
  have hi := cross_integrable B hL hd hd1 ⟨hC, hA, hKA, hu⟩ ⟨hE, hD, hKD, hv⟩
  have hleft : ∀ᵐ s ∂volume.restrict (Ioo 0 L),
      d s * B (u s) (v (L-s)) - (∫ t in Ioo 0 L, cross B A d u v L t s) =
        d s * B (u s) (g (L-s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact subtract_reverse B hv hadj hs
  have hright : ∀ᵐ t ∂volume.restrict (Ioo 0 L),
      d t * B (u t) (v (L-t)) - (∫ s in Ioo 0 L, cross B A d u v L t s) =
        d t * B (f t) (v (L-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact subtract_forward B hu ht
  refine ⟨(hp.sub hi.integral_prod_right).congr hleft,
    (hp.sub hi.integral_prod_left).congr hright, ?_⟩
  rw [← integral_congr_ae hleft, ← integral_congr_ae hright]
  refine (integral_sub hp hi.integral_prod_right).trans
    (Eq.trans ?_ (integral_sub hp hi.integral_prod_left).symm)
  exact congrArg₂ (· - ·) rfl (integral_integral_swap hi).symm

end Finn.DuhamelExchange
