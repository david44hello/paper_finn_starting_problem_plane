-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! Project arbitrary space-time tests onto the prescribed spatial bump,
keeping time differentiation and the time support explicit. -/

def UnitBump (ρ : Scalar) := SmoothTest annulus ρ ∧ (∫ y, ρ y) = 1

def average (ρ : Scalar) (f : Probe) (t : ℝ) := ∫ y, ρ y * f (t,y)

variable {ρ : Scalar} {I : Set ℝ} {f : Probe}

theorem average_restrict (ρ : Scalar) (f : Probe) :
    average ρ f = fun t => ∫ y in tsupport ρ, ρ y * f (t,y) := by
  funext t
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy => by simp [image_eq_zero_of_notMem_tsupport hy])).symm

theorem average_test (hr : UnitBump ρ) (hf : ScalarTest I f) : TimeTest I (average ρ f) := by
  have hk := hf.2.1.image continuous_fst
  have hs : tsupport (average ρ f) ⊆ Prod.fst '' tsupport f := by
    refine closure_minimal ?_ hk.isClosed
    intro t ht
    by_contra he
    have hz (y : Plane) : f (t,y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hy => he ⟨(t,y), hy, rfl⟩
    exact ht (by simp [average, hz])
  refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
  · rw [average_restrict]
    apply ContDiff.parametric_integral hr.1.2.1 (Subset.rfl) hr.1.2.1.measure_lt_top.ne
    exact (hr.1.1.comp contDiff_snd).mul hf.1
  · rintro _ ⟨p, hp, rfl⟩
    exact (hf.2.2 hp).1

theorem average_deriv (hr : UnitBump ρ) (hf : ScalarTest I f) (t : ℝ) :
    deriv (average ρ f) t = average ρ (dt f) t := by
  let G := fun t y => ρ y * f (t,y)
  have hg : ContDiff ℝ ∞ (Function.uncurry G) := (hr.1.1.comp contDiff_snd).mul hf.1
  have hg1 : ContDiff ℝ 1 (Function.uncurry G) := hg.of_le (by simp)
  have he := hasFDerivAt_integral_of_contDiffOn (f := G) (𝕜 := ℝ) (μ := volume)
    (univ_mem (α := ℝ) (f := 𝓝 t)) hr.1.2.1 hr.1.2.1.measure_lt_top.ne Subset.rfl
    hg1.contDiffOn
  have hD : Continuous (fun y => fderiv ℝ (fun r => G r y) t) := by
    have hh (y : Plane) : fderiv ℝ (fun r => G r y) t =
        (fderiv ℝ (Function.uncurry G) (t,y)).comp (ContinuousLinearMap.inl ℝ ℝ Plane) := by
      have ha := ((hg.differentiable (by simp)) (t,y)).hasFDerivAt.comp t
        ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) y t))
      exact ha.fderiv
    simp_rw [hh]
    exact ((hg.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  rw [average_restrict, average_restrict]
  change deriv (fun x => ∫ y in tsupport ρ, G x y) t = _
  rw [he.hasDerivAt.deriv, ContinuousLinearMap.integral_apply
    (hD.continuousOn.integrableOn_compact hr.1.2.1)]
  apply integral_congr_ae
  filter_upwards with y
  have ht : ContDiff ℝ ∞ (fun r => f (r,y)) := hf.1.comp (contDiff_id.prodMk contDiff_const)
  change deriv (fun r => ρ y * f (r,y)) t = ρ y * dt f (t,y)
  rw [deriv_const_mul (ρ y) (ht.differentiable (by simp) t), ← dt_slice hf.1 (t,y)]

theorem exists_unitBump : ∃ ρ, UnitBump ρ := by
  let x : Plane := (5/4,0)
  have hx : x ∈ annulus := by
    have he : radius x = 5/4 := by
      simp only [radius, x, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Real.sqrt_sq (show (0:ℝ) ≤ 5/4 by norm_num)]
    norm_num [annulus, he]
  have ho : IsOpen annulus := isOpen_Ioo.preimage continuous_radius
  obtain ⟨a, hs, hk, ha, hb, he⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hx)
  have hp : 0 < ∫ y, a y := ha.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hk (fun y => (hb (mem_range_self y)).1) (by rw [he]; norm_num : a x ≠ 0)
  let c := (∫ y, a y)⁻¹
  refine ⟨(fun _ => c) * a, ⟨contDiff_const.mul ha, hk.mul_left,
    tsupport_mul_subset_right.trans hs⟩, ?_⟩
  simp only [Pi.mul_apply, integral_const_mul, c, inv_mul_cancel₀ hp.ne']

end Finn.Vorticity
