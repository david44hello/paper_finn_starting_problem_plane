-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneLinearBounds
public import Finn.WholeLinear
public import Finn.WindowVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneLinear
open Finn.Representation

/-! Integrability before the spatial testing and before commuting the
integrals. The argument includes all L^(4/3) test fields. -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : Field}

structure Absolute (μ : Measure α) (F : Plane → α → Vec) : Prop where
  joint : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ)
  finite : four (fun y => ∫⁻ p, ‖F y p‖ₑ ∂μ) < ⊤

namespace Absolute
variable [SFinite μ] {F : Plane → α → Vec}

theorem ae_integrable (ha : Absolute μ F) : ∀ᵐ y, Integrable (F y) μ := by
  have hm := ha.joint.eNorm.lintegral_prod_right'
  have h4 := ENNReal.pow_lt_top (n := 4) ha.finite
  rw [four_pow] at h4
  filter_upwards [ha.joint.prodMk_left, ae_lt_top' (hm.pow_const (4 : ℕ)) h4.ne] with y hy h
  exact ⟨hy, hasFiniteIntegral_iff_eNorm.mpr
    ((ENNReal.pow_lt_top_iff.mp h).resolve_right (by norm_num))⟩

theorem memLp (ha : Absolute μ F) : MemLp (fun y => ∫ p, F y p ∂μ) 4 volume := by
  have hm : AEStronglyMeasurable (fun y => ∫ p, F y p ∂μ) volume :=
    ha.joint.integral_prod_right'
  apply (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4 : ℝ≥0∞) ≠ 0)).mpr
  rw [← four_eNorm hm]
  exact (four_mono (ae_of_all _ fun _ => eNorm_integral_le_lintegral_eNorm _)).trans_lt ha.finite

/-- The product of norms is integrable even without any cancellations. -/
theorem test_norm (ha : Absolute μ F) (hφ : MemLp φ (4/3) volume) :
    Integrable (fun q : Plane × α => ‖F q.1 q.2‖ * ‖φ q.1‖) (volume.prod μ) := by
  refine ⟨ha.joint.norm.mul hφ.aestronglyMeasurable.comp_fst.norm,
    hasFiniteIntegral_iff_eNorm.mpr ((lintegral_prod_le _).trans_lt ?_)⟩
  have hp : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp
    ha.joint.eNorm.lintegral_prod_right' hφ.aestronglyMeasurable.eNorm
  have hq := hφ.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp)
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)) hφ.aestronglyMeasurable,
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at hq
  simp only [Pi.mul_apply, ENNReal.rpow_ofNat] at hh
  refine lt_of_le_of_lt ?_ (hh.trans_lt (ENNReal.mul_lt_top ha.finite hq))
  apply lintegral_mono
  intro y
  change (∫⁻ p, ‖‖F y p‖ * ‖φ y‖‖ₑ ∂μ) ≤ (∫⁻ p, ‖F y p‖ₑ ∂μ) * ‖φ y‖ₑ
  simp_rw [eNorm_mul, eNorm_norm]
  exact (lintegral_mul_const' _ _ eNorm_ne_top).le

theorem test (ha : Absolute μ F) (hφ : MemLp φ (4/3) volume) :
    Integrable (fun q : Plane × α => inner ℝ (F q.1 q.2) (φ q.1)) (volume.prod μ) :=
  (ha.test_norm hφ).mono' (ha.joint.inner hφ.aestronglyMeasurable.comp_fst)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

theorem fubini (ha : Absolute μ F) (hφ : MemLp φ (4/3) volume) :
    (∫ y, inner ℝ (∫ p, F y p ∂μ) (φ y)) = ∫ p, ∫ y, inner ℝ (F y p) (φ y) ∂volume ∂μ := by
  refine Eq.trans ?_ (integral_integral_swap (ha.test hφ))
  refine integral_congr_ae ?_
  filter_upwards [ha.ae_integrable] with y hy
  rw [real_inner_comm, ← integral_inner hy]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

end Absolute

/-- The delay interval is open at both ends, as in WholeLinear.Formula. -/
abbrev delays (r : ℝ) := volume.restrict (Ioo 0 r)

def total (r : ℝ) (F : Plane → ℝ → Field) : Field := fun y =>
  ∫ τ in Ioo 0 r, ∫ z, F y τ z

structure Delay (r : ℝ) (F : Plane → ℝ → Field) : Prop where
  joint : AEStronglyMeasurable (fun q : Plane × ℝ × Plane => F q.1 q.2.1 q.2.2)
    (volume.prod ((delays r).prod volume))
  finite : (∫⁻ τ in Ioo 0 r, four (fun y => ∫⁻ z, ‖F y τ z‖ₑ)) < ⊤

namespace Delay
variable {r : ℝ} {F : Plane → ℝ → Field}

theorem of_power (hr : 0 < r) {A : ℝ≥0∞} (ha : A < ⊤) {e : ℝ} (he : -1 < e)
    (hm : AEStronglyMeasurable (fun q : Plane × ℝ × Plane => F q.1 q.2.1 q.2.2)
      (volume.prod ((delays r).prod volume)))
    (hb : ∀ᵐ τ ∂delays r,
      four (fun y => ∫⁻ z, ‖F y τ z‖ₑ) ≤ A * ENNReal.ofReal (τ ^ e)) : Delay r F := by
  refine ⟨hm, (lintegral_mono_ae hb).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ ha.ne, delays, Window.lintegral_power hr he]
  exact ENNReal.mul_lt_top ha ENNReal.ofReal_lt_top

theorem absolute (hd : Delay r F) :
    Absolute ((delays r).prod volume) (fun y p => F y p.1 p.2) := by
  have hp := measurePreserving_prodAssoc (volume : Measure Plane) (delays r)
    (volume : Measure Plane)
  have hm := hd.joint.eNorm.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  change AEMeasurable (fun q : (Plane × ℝ) × Plane => ‖F q.1.1 q.1.2 q.2‖ₑ)
    ((volume.prod (delays r)).prod volume) at hm
  have h := four_integral (μ := delays r) (fun τ y => ∫⁻ z, ‖F y τ z‖ₑ)
    hm.lintegral_prod_right'.prod_swap
  refine ⟨hd.joint, (four_mono ?_).trans_lt (h.trans_lt hd.finite)⟩
  exact ae_of_all _ fun _ => lintegral_prod_le _

theorem ae_integrable (hd : Delay r F) :
    ∀ᵐ y, Integrable (Function.uncurry (F y)) ((delays r).prod volume) :=
  hd.absolute.ae_integrable

theorem integrates (hd : Delay r F) :
    ∀ᵐ y, Integrates (Ioo 0 r) univ (F y) (total r F y) := by
  filter_upwards [hd.ae_integrable] with y hy
  constructor
  · rw [dx, Measure.restrict_univ]
    exact hy.prod_right_ae
  · rw [dx, Measure.restrict_univ]
    exact hy.integral_prod_left
  rw [dx, Measure.restrict_univ]
  rfl

theorem value (hd : Delay r F) :
    (fun y => ∫ p, F y p.1 p.2 ∂(delays r).prod volume) =ᵐ[volume] total r F := by
  filter_upwards [hd.ae_integrable] with y hy using integral_prod _ hy

theorem memLp (hd : Delay r F) : MemLp (total r F) 4 volume :=
  hd.absolute.memLp.ae_eq hd.value

theorem test (hd : Delay r F) (hφ : MemLp φ (4/3) volume) :
    Integrable (fun q : Plane × ℝ × Plane => inner ℝ (F q.1 q.2.1 q.2.2) (φ q.1))
      (volume.prod ((delays r).prod volume)) :=
  hd.absolute.test hφ

theorem fubini (hd : Delay r F) (hφ : MemLp φ (4/3) volume) :
    (∫ y, inner ℝ (total r F y) (φ y)) =
      ∫ τ in Ioo 0 r, ∫ z, ∫ y, inner ℝ (F y τ z) (φ y) := by
  refine Eq.trans ?_ ((hd.absolute.fubini hφ).trans
    (integral_prod _ (hd.test hφ).integral_prod_right))
  exact integral_congr_ae (hd.value.mono fun y hy => congrArg (inner ℝ · (φ y)) hy.symm)

end Delay
end Finn.PlaneLinear
