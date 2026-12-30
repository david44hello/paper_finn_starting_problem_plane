-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityStream

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! The mean identity. Use the single solenoidal test corresponding to
η(t)(ζχ - χ), the difference of the two tests in the paper. Its spatial
derivatives vanish near the body although the scalar need not vanish. -/

def TimeTest (I : Set ℝ) (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ I

def DiskTest (χ : Scalar) : Prop := SmoothTest univ χ ∧ ∀ y ∈ disk 2, χ y = 1

theorem exists_diskTest : ∃ χ, DiskTest χ := by
  have hs : Geometry.closedDisk 2 ⊆ disk 3 :=
    fun _ hy => lt_of_le_of_lt hy (by norm_num : (2:ℝ) < 3)
  obtain ⟨χ, hχ, _, hsup, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (show IsOpen (disk 3) from isOpen_lt continuous_radius continuous_const)
    (Geometry.isCompact_closedDisk _).isClosed hs
  refine ⟨χ, ⟨hχ, ?_, subset_univ _⟩, fun y hy => (hone y).mp (show radius y ≤ 2 from
    le_of_lt (show radius y < 2 from hy))⟩
  apply (Geometry.isCompact_closedDisk 3).of_isClosed_subset (isClosed_tsupport _)
  rw [tsupport, hsup]
  exact closure_minimal (fun y hy => show radius y ≤ 3 from
    le_of_lt (show radius y < 3 from hy)) (Geometry.isCompact_closedDisk _).isClosed

def χdiff (ζ χ : Scalar) : Scalar := ζ * χ - χ

def combined (ζ χ : Scalar) (η : ℝ → ℝ) (p : ST) : ℝ := η p.1 * χdiff ζ χ p.2

variable {ζ χ : Scalar} {η h : ℝ → ℝ} {I : Set ℝ} {Ω : Set Plane}
  {v : Flow} {F : Stress} {ψ : ℝ → Scalar}

theorem Mask.diff_eq (hz : Mask ζ) (hc : DiskTest χ) : χdiff ζ χ = ζ - (fun _ => 1) := by
  funext y
  by_cases hy : radius y < 2
  · simp [χdiff, hc.2 y hy]
  · simp [χdiff, hz.outer y (by linarith)]

theorem smooth_diff (hz : Mask ζ) (hc : DiskTest χ) : ContDiff ℝ ∞ (χdiff ζ χ) :=
  (hz.smooth.mul hc.1.1).sub hc.1.1

theorem Dx_diff (hz : Mask ζ) (hc : DiskTest χ) (i : Fin 2) :
    Dx i (χdiff ζ χ) = Dx i ζ := by
  rw [hz.diff_eq hc]
  funext y
  change fderiv ℝ (fun z => ζ z - 1) y (axis i) = _
  rw [fderiv_sub_const]
  rfl

theorem test_combined (hz : Mask ζ) (hc : DiskTest χ) (ht : TimeTest I η) :
    ScalarTest I (combined ζ χ η) := by
  have hd : HasCompactSupport (χdiff ζ χ) := hc.1.2.1.mul_left.sub hc.1.2.1
  have hk : IsCompact (tsupport η ×ˢ tsupport (χdiff ζ χ)) := ht.2.1.prod hd
  have he : tsupport (combined ζ χ η) ⊆ tsupport η ×ˢ tsupport (χdiff ζ χ) := by
    refine closure_minimal ?_ hk.isClosed
    intro p hp
    exact ⟨subset_tsupport η (left_ne_zero_of_mul hp),
      subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  exact ⟨(ht.1.comp contDiff_fst).mul ((smooth_diff hz hc).comp contDiff_snd),
    hk.of_isClosed_subset (isClosed_tsupport _) he, fun p hp => ⟨ht.2.2 (he hp).1, mem_univ _⟩⟩

theorem Dx_combined (hz : Mask ζ) (hc : DiskTest χ) (η : ℝ → ℝ) (t : ℝ) (i : Fin 2) :
    Dx i (slice (combined ζ χ η) t) = η t • Dx i ζ := by
  change Dx i (η t • χdiff ζ χ) = _
  rw [Dx_scale (smooth_diff hz hc), Dx_diff hz hc]

theorem support_combined (hz : Mask ζ) (hc : DiskTest χ) (η : ℝ → ℝ) :
    tsupport (Function.uncurry (rot (combined ζ χ η))) ⊆ Prod.snd ⁻¹' band := by
  refine closure_minimal ?_ (compact_band.isClosed.preimage continuous_snd)
  intro p hp
  by_contra hh
  have he (i : Fin 2) : Dx i ζ p.2 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h₁ => hh (hz.support_Dx i h₁)
  apply hp
  ext i
  fin_cases i <;> simp [Function.uncurry, rot, Geometry.streamVelocity, Dx_combined hz hc, he]

theorem adj_combined (hz : Mask ζ) (hc : DiskTest χ) (ht : TimeTest I η) (t : ℝ) :
    adj h (combined ζ χ η) t = deriv η t • χdiff ζ χ + η t • comm ζ (h t) := by
  have he : slice (dt (combined ζ χ η)) t = deriv η t • χdiff ζ χ := by
    funext y
    change dt (combined ζ χ η) (t,y) = deriv η t * χdiff ζ χ y
    rw [← dt_slice (test_combined hz hc ht).1]
    exact deriv_mul_const (ht.1.differentiable (by simp) t) (χdiff ζ χ y)
  unfold adj Δs
  rw [he, Dx_combined hz hc, Dx_combined hz hc, Dx_scale (smooth_Dx hz.smooth 0),
    Dx_scale (smooth_Dx hz.smooth 1)]
  funext y
  simp [comm, Δs]
  ring

theorem Dx_adj_combined (hz : Mask ζ) (hc : DiskTest χ) (ht : TimeTest I η)
    (t : ℝ) (i : Fin 2) :
    Dx i (adj h (combined ζ χ η) t) = deriv η t • Dx i ζ + η t • Dx i (comm ζ (h t)) := by
  have ha : ContDiff ℝ ∞ (deriv η t • χdiff ζ χ) :=
    (smooth_diff hz hc).const_smul (deriv η t)
  have hb : ContDiff ℝ ∞ (η t • comm ζ (h t)) := (smooth_comm hz.smooth _).const_smul (η t)
  rw [adj_combined hz hc ht, Dx_add ha hb, Dx_scale (smooth_diff hz hc),
    Dx_scale (smooth_comm hz.smooth _), Dx_diff hz hc]

def meanTerms (ζ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (η : ℝ → ℝ) (p : ST) :=
  deriv η p.1 * curlTerm (v p.1 p.2) ζ p.2 + η p.1 * b₀ ζ h v F p.1 p.2

theorem balance_combined (hz : Mask ζ) (hc : DiskTest χ) (ht : TimeTest I η) :
    balance h v F (combined ζ χ η) = meanTerms ζ h v F η := by
  funext p
  simp only [balance, meanTerms, b₀, curlTerm, forceTerm, Dx_adj_combined hz hc ht,
    Dx_combined hz hc, Dx_scale (smooth_Dx hz.smooth _), Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_two]
  ring

theorem mean_test (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hz : Mask ζ)
    (hc : DiskTest χ) (ht : TimeTest I η) : Vanishes (meanTerms ζ h v F η) := by
  rw [← balance_combined hz hc ht]
  apply pressure_rot hm (test_combined hz hc ht)
  · exact fun _ hp => ho (band_subset (support_combined hz hc η hp)).1
  intro p hp
  have he : p.2 ∉ band := fun hy => hp (ho (band_subset hy).1)
  have ha : b₀ ζ h v F p.1 p.2 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h₁ => he (hz.support_b₀ h v F p.1 h₁)
  have hb (i : Fin 2) : Dx i ζ p.2 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h₁ => he (hz.support_Dx i h₁)
  simp [balance_combined hz hc ht, meanTerms, ha, curlTerm, hb]

def m (ζ : Scalar) (v : Flow) (ψ : ℝ → Scalar) (t : ℝ) := ∫ y, q ζ (v t) (ψ t) y

def gHat (ζ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (t : ℝ) := ∫ y, b₀ ζ h v F t y

def Streams (I : Set ℝ) (v : Flow) (ψ : ℝ → Scalar) : Prop :=
  ∀ᵐ t : ℝ, t ∈ I → Stream (v t) (ψ t)

theorem TimeTest.dt_zero (ht : TimeTest I η) {t : ℝ} (he : t ∉ I) : deriv η t = 0 :=
  deriv_of_notMem_tsupport fun hh => he (ht.2.2 hh)

theorem Vanishes.time {a : Probe} (ha : Vanishes a) {b : ℝ → ℝ}
    (he : ∀ᵐ t : ℝ, Integrable (slice a t) → (∫ y, a (t,y)) = b t) :
    Integrable b ∧ (∫ t, b t) = 0 := by
  have hi : Integrable a (volume.prod volume) := ha.1
  have hh : (fun t => ∫ y, a (t,y)) =ᵐ[volume] b := by
    filter_upwards [he, hi.prod_right_ae] with t ht hs using ht hs
  exact ⟨hi.integral_prod_left.congr hh,
    (integral_congr_ae hh).symm.trans ((integral_prod _ hi).symm.trans ha.2)⟩

/-- Distributional -m' = ĝ, with an arbitrary compact smooth temporal test.
Fubini is applied to an integrable momentum test. Its first summand is
integrable on each good slice, which also justifies splitting off the second. -/
theorem mean_identity (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hz : Mask ζ)
    (hs : Streams I v ψ) (ht : TimeTest I η) :
    Integrable (fun t => η t * gHat ζ h v F t - deriv η t * m ζ v ψ t) ∧
    (∫ t, η t * gHat ζ h v F t - deriv η t * m ζ v ψ t) = 0 := by
  obtain ⟨χ, hc⟩ := exists_diskTest
  apply (mean_test hm ho hz hc ht).time
  filter_upwards [hs] with t hs
  intro hi
  by_cases he : t ∈ I
  · have ha := (hz.curl_integrable (hs he)).const_mul (deriv η t)
    have hb : Integrable (fun y => η t * b₀ ζ h v F t y) := by
      have hh := hi.sub' ha
      simpa only [slice, meanTerms, add_sub_cancel_left] using hh
    simp only [meanTerms, integral_add ha hb, integral_const_mul, gHat, m, mean_eq hz (hs he)]
    ring
  · simp [meanTerms, ht.dt_zero he, image_eq_zero_of_notMem_tsupport
      (show t ∉ tsupport η from fun hh => he (ht.2.2 hh))]

end Finn.Vorticity
