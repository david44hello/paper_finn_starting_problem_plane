-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityEquation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! Separate integrability of the two sides of -m' = ĝ. -/

variable {ζ : Scalar} {h η : ℝ → ℝ} {I : Set ℝ} {Ω : Set Plane}
  {v : Flow} {F : Stress} {ψ : ℝ → Scalar}

theorem TimeTest.derivative (ht : TimeTest I η) : TimeTest I (deriv η) :=
  ⟨ContDiff.deriv' (ht.1.of_le (by simp)), ht.2.1.deriv, tsupport_deriv_subset.trans ht.2.2⟩

theorem time_space_compact {g : Scalar} (hη : HasCompactSupport η) (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : ST => η p.1 * g p.2) := by
  have hk : IsCompact (tsupport η ×ˢ tsupport g) := hη.prod hg
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ hk.isClosed
  exact fun p hp => ⟨subset_tsupport η (left_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩

theorem tested_curl_integrable (hz : Mask ζ) (hl : LocalStreamData v ψ) (ht : TimeTest I η) :
    Integrable (fun p : ST => η p.1 * curlTerm (v p.1 p.2) ζ p.2) := by
  have hi (i : Fin 2) : Integrable (fun p : ST =>
      η p.1 * (U (v p.1 p.2) i * Dx i ζ p.2)) := by
    have hc := time_space_compact ht.2.1 (hz.Dx_test i).2.1
    have hd : Continuous (fun p : ST => η p.1 * Dx i ζ p.2) :=
      (ht.1.continuous.comp continuous_fst).mul ((hz.Dx_test i).1.continuous.comp continuous_snd)
    convert (hl.rotated i).integrable_smul_right_of_hasCompactSupport hd hc using 1
    funext p
    simp only [smul_eq_mul]
    ring
  simp only [curlTerm, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => hi i

theorem tested_m_integrable (hz : Mask ζ) (hs : Streams I v ψ) (hl : LocalStreamData v ψ)
    (ht : TimeTest I η) : Integrable (fun t => η t * m ζ v ψ t) := by
  have hi : Integrable (fun p : ST => η p.1 * curlTerm (v p.1 p.2) ζ p.2)
      (volume.prod volume) := tested_curl_integrable hz hl ht
  apply hi.integral_prod_left.neg.congr
  filter_upwards [hs] with t hs
  by_cases he : t ∈ I
  · simp [integral_const_mul, m, mean_eq hz (hs he)]
  · simp [image_eq_zero_of_notMem_tsupport (show t ∉ tsupport η from fun hh => he (ht.2.2 hh))]

theorem mean_split (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hz : Mask ζ)
    (hs : Streams I v ψ) (hl : LocalStreamData v ψ) (ht : TimeTest I η) :
    Integrable (fun t => η t * gHat ζ h v F t) ∧
    Integrable (fun t => deriv η t * m ζ v ψ t) ∧
    (∫ t, η t * gHat ζ h v F t) = ∫ t, deriv η t * m ζ v ψ t := by
  have he := mean_identity hm ho hz hs ht
  have hb := tested_m_integrable hz hs hl ht.derivative
  have ha : Integrable (fun t => η t * gHat ζ h v F t) := by
    simpa only [sub_add_cancel] using he.1.fun_add hb
  exact ⟨ha, hb, sub_eq_zero.mp ((integral_sub ha hb).symm.trans he.2)⟩

theorem tested_b₀_integrable (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hz : Mask ζ)
    (hl : LocalStreamData v ψ) (ht : TimeTest I η) :
    Integrable (fun p : ST => η p.1 * b₀ ζ h v F p.1 p.2) := by
  obtain ⟨χ, hc⟩ := exists_diskTest
  have he := (mean_test hm ho hz hc ht).1.sub' (tested_curl_integrable hz hl ht.derivative)
  simpa only [meanTerms, add_sub_cancel_left] using he

end Finn.Vorticity
