-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneEvolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneForce

open Vorticity FarSource PlaneUnique

/-! The corrected curl tested on the translate of any fixed compact
function solves an integrated scalar equation in physical time. -/

structure Problem (s t : ℝ) (p q : ℝ≥0∞) (h : Speed) (w : Flow) (c : Coefficients) : Prop where
  lt : s < t
  hp : 1 ≤ p
  hh : Continuous h
  range : ∀ r, |h r| ≤ 1
  velocity : ∀ r ∈ Icc s t, MemLp (w r) p volume
  bounded : (⨆ r ∈ Icc s t, eLpNorm (w r) p volume) < ⊤
  trace : CurlFlow.curlContinuous (Icc s t) w
  load : Load s t q c
  equation : ∀ φ, ScalarTest (Ioo s t) φ → Vanishes (CurlFlow.balance h w c φ)

namespace Problem

variable {s t : ℝ} {p q : ℝ≥0∞} {h : Speed} {w : Flow} {c : Coefficients}
    {g : Scalar} (P : Problem s t p q h w c)

include P

theorem integral_identity (hg : SmoothTest univ g) (x : Plane) (η : Speed)
    (hη : TimeTest (Ioo s t) η) :
    (∫ r, deriv η r * M w g r x + η r * source w c h g x r) = 0 := by
  let φ := separated η (moved g x)
  have hf := scalar_test hη (smooth_moved hg x)
  obtain ⟨hi,he⟩ := P.equation φ hf
  rw [Measure.volume_eq_prod, integral_prod _ hi] at he
  refine Eq.trans (integral_congr_ae ?_) he
  have hr := (ae_restrict_iff' measurableSet_Ioo).mp (P.load.recover hg)
  filter_upwards [hr] with r hr'
  by_cases hrt : r ∈ Ioo s t
  · exact (balance_integral hη hg h P.hp (P.velocity r (Ioo_subset_Icc_self hrt)) x
      (hr' hrt x)).symm
  have hz : η r = 0 := image_eq_zero_of_notMem_tsupport fun h => hrt (hη.2.2 h)
  have hd := hη.dt_zero hrt
  simp only [hd,hz,zero_mul,add_zero]
  symm
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  simp [φ,balance_sep hη hg,hz,hd]

theorem time_cont (hg : SmoothTest univ g) (x : Plane) :
    ContinuousOn (fun r => M w g r x) (Icc s t) :=
  P.trace _ (smooth_moved hg x)

theorem source_integrable (hg : SmoothTest univ g) (x : Plane) :
    IntegrableOn (source w c h g x) (Ioo s t) := by
  have hc : ContinuousOn (fun r => Δs (M w g r) x + h r * Dx 0 (M w g r) x) (Icc s t) := by
    have hd := ((P.time_cont (test_dx (test_dx hg 0) 0) x).add
      (P.time_cont (test_dx (test_dx hg 1) 1) x)).add
      (P.hh.continuousOn.mul (P.time_cont (test_dx hg 0) x))
    refine hd.congr fun r hr => ?_
    simp only [Δs, Pi.add_apply, Pi.mul_apply, M_Dx P.hp (P.velocity _ hr) hg,
      M_Dx P.hp (P.velocity _ hr) (test_dx hg _)]
  exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add (P.load.response_integrable hg x)

theorem data (hg : SmoothTest univ g) :
    HeatPair.Data s t h (M w g) (R c g) := by
  refine ⟨P.lt,P.hh,P.range,M_continuousOn P.hp P.velocity P.bounded P.trace hg,
    M_smooth P.hp P.velocity hg, M_bound P.hp P.velocity P.bounded hg,
    M_joint_dx P.hp P.velocity P.bounded P.trace hg, M_joint_dxx P.hp P.velocity P.bounded P.trace hg,
    P.load.response_joint hg,P.load.response_bound hg,?_⟩
  intro a b hsa hab hbt x
  exact weak_integral (P.time_cont hg x) (P.source_integrable hg x) (P.integral_identity hg x)
    a b hsa hab hbt

end Problem

end Finn.PlaneForce
