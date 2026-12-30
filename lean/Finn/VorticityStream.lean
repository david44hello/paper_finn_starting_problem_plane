-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityCut

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! Weak streams in Lemma 5. With the sign convention of the paper
U v = -∇ψ. The stream on the body is irrelevant and can be extended by
zero. The assumption below involves only first weak derivatives on the
exterior of the unit disk. -/

def ZeroIntegral (g : Scalar) : Prop := Integrable g ∧ (∫ y, g y) = 0

def defect (v : Field) (ψ : Scalar) (i : Fin 2) (g : Scalar) : Scalar :=
  fun y => ψ y * Dx i g y - U (v y) i * g y

structure Stream (v : Field) (ψ : Scalar) : Prop where
  localψ : LocallyIntegrable ψ volume
  localU : ∀ i, LocallyIntegrable (fun y => U (v y) i) volume
  parts : ∀ i g, SmoothTest outside g → (∫ y, ψ y * Dx i g y) = ∫ y, U (v y) i * g y

/-- The normalized classical input, with its annular Poincaré constant.
The weak identities use just the Stream component. -/
structure AnnularStream (v : Field) (ψ : Scalar) (C : ℝ≥0∞) : Prop extends Stream v ψ where
  normalized : (∫ y, ψ y ∂dx annulus) = 0
  sixth : MemLp v 6 (dx annulus)
  poincare : eLpNorm ψ 6 (dx annulus) ≤ C * eLpNorm v 6 (dx annulus)
  finite : C < ⊤

def tilde (ζ : Scalar) (v : Field) (ψ : Scalar) : Field :=
  fun y => ζ y • v y - ψ y • Geometry.streamVelocity ζ y

def q (ζ : Scalar) (v : Field) (ψ : Scalar) : Scalar :=
  fun y => -2 * curlTerm (v y) ζ y + ψ y * Δs ζ y

variable {ζ g k ψ : Scalar} {v : Field}

theorem ZeroIntegral.add (hg : ZeroIntegral g) (hk : ZeroIntegral k) :
    ZeroIntegral (fun y => g y + k y) :=
  ⟨hg.1.add hk.1, by rw [integral_add hg.1 hk.1, hg.2, hk.2, add_zero]⟩

theorem ZeroIntegral.sub (hg : ZeroIntegral g) (hk : ZeroIntegral k) :
    ZeroIntegral (fun y => g y - k y) :=
  ⟨hg.1.sub hk.1, by rw [integral_sub hg.1 hk.1, hg.2, hk.2, sub_zero]⟩

theorem Stream.ibp (hs : Stream v ψ) (i : Fin 2) (hg : SmoothTest outside g) :
    ZeroIntegral (defect v ψ i g) := by
  have ha : Integrable (fun y => ψ y * Dx i g y) :=
    hs.localψ.integrable_smul_right_of_hasCompactSupport (smooth_Dx hg.1 i).continuous
      (hg.2.1.fderiv_apply ℝ (axis i))
  have hb : Integrable (fun y => U (v y) i * g y) :=
    (hs.localU i).integrable_smul_right_of_hasCompactSupport hg.1.continuous hg.2.1
  exact ⟨ha.sub hb, (integral_sub ha hb).trans (sub_eq_zero.mpr (hs.parts i _ hg))⟩

theorem Mask.support_q (hz : Mask ζ) (v : Field) (ψ : Scalar) : tsupport (q ζ v ψ) ⊆ band := by
  apply support_of_zero_off
  intro y hy
  obtain ⟨_, he⟩ := hz.const_off hy
  simp [q, curlTerm, Δs, fun j => (Dx_zero he j).eq_of_nhds,
    fun j k => (Dx_zero (Dx_zero he j) k).eq_of_nhds]

theorem Mask.outer_tilde (hz : Mask ζ) (v : Field) (ψ : Scalar) {y : Plane}
    (hy : 11/8 < radius y) : tilde ζ v ψ y = v y := by
  have he : ζ =ᶠ[𝓝 y] fun _ => 1 :=
    (continuous_radius.continuousAt.eventually (lt_mem_nhds hy)).mono
      fun z h₁ => hz.outer z (le_of_lt h₁)
  ext i
  fin_cases i <;> simp [tilde, Geometry.streamVelocity, he.eq_of_nhds,
    fun j => (Dx_zero he j).eq_of_nhds]

theorem Mask.mul_test (hz : Mask ζ) (hg : SmoothTest univ g) :
    SmoothTest outside (ζ * g) := by
  refine ⟨hz.smooth.mul hg.1, hg.2.1.mul_left, tsupport_mul_subset_left.trans ?_⟩
  have he : tsupport ζ ⊆ {z | 9/8 ≤ radius z} := by
    refine closure_minimal ?_ (isClosed_le continuous_const continuous_radius)
    intro z hz'
    exact le_of_not_gt fun hh => hz' (hz.inner z hh.le)
  exact fun _ hy => lt_of_lt_of_le (by norm_num : (1:ℝ) < 9/8) (he hy)

theorem Mask.Dx_test (hz : Mask ζ) (i : Fin 2) : SmoothTest outside (Dx i ζ) :=
  ⟨smooth_Dx hz.smooth i,
    compact_band.of_isClosed_subset (isClosed_tsupport _) (hz.support_Dx i),
    fun _ hy => (band_subset (hz.support_Dx i hy)).1⟩

theorem Mask.Dx_mul_test (hz : Mask ζ) (i : Fin 2) (hg : ContDiff ℝ ∞ g) :
    SmoothTest outside (Dx i ζ * g) :=
  ⟨(smooth_Dx hz.smooth i).mul hg, (hz.Dx_test i).2.1.mul_right,
    tsupport_mul_subset_left.trans (hz.Dx_test i).2.2⟩

/-- The product rule identifies the cut velocity as ∇⊥(ζψ) weakly on the plane. -/
theorem cut_stream (hz : Mask ζ) (hs : Stream v ψ) (i : Fin 2) (hg : SmoothTest univ g) :
    ZeroIntegral (defect (tilde ζ v ψ) (ζ * ψ) i g) := by
  convert hs.ibp i (hz.mul_test hg) using 1
  funext y
  fin_cases i <;> simp [defect, Dx_mul hz.smooth hg.1, U, tilde, Geometry.streamVelocity] <;> ring

theorem tilde_solenoidal (hz : Mask ζ) (hs : Stream v ψ) : Solenoidal univ (tilde ζ v ψ) := by
  intro g hg
  have ht (i : Fin 2) : SmoothTest univ (Dx i g) :=
    ⟨smooth_Dx hg.1 i, hg.2.1.fderiv_apply ℝ (axis i), subset_univ _⟩
  have he := (cut_stream hz hs 0 (ht 1)).sub (cut_stream hz hs 1 (ht 0))
  rw [dx, Measure.restrict_univ]
  refine Eq.trans (integral_congr_ae (ae_of_all _ ?_)) he.2
  intro y
  simp [defect, U, Fin.sum_univ_two, Dx_comm hg.1 1 0]
  ring

/-- Spatial form of ζ curl v = curl(∇⊥(ζψ)) - q. The difference of
the two test integrands is integrable even for a smooth noncompact g. -/
theorem curl_correction (hz : Mask ζ) (hs : Stream v ψ) (hg : ContDiff ℝ ∞ g) :
    ZeroIntegral (fun y => curlTerm (v y) (ζ * g) y -
      (curlTerm (tilde ζ v ψ y) g y - q ζ v ψ y * g y)) := by
  convert (hs.ibp 0 (hz.Dx_mul_test 0 hg)).add (hs.ibp 1 (hz.Dx_mul_test 1 hg)) using 1
  funext y
  simp [defect, curlTerm, Dx_mul hz.smooth hg, Dx_mul (smooth_Dx hz.smooth _) hg,
    U, tilde, Geometry.streamVelocity, q, Δs, Fin.sum_univ_two]
  ring

theorem integrable_curlTerm (hs : Stream v ψ) {Ω : Set Plane} (hg : SmoothTest Ω g) :
    Integrable (fun y => curlTerm (v y) g y) := by
  exact integrable_finsetSum _ fun i _ =>
    (hs.localU i).integrable_smul_right_of_hasCompactSupport (smooth_Dx hg.1 i).continuous
      (hg.2.1.fderiv_apply ℝ (axis i))

theorem cut_curl (hz : Mask ζ) (hs : Stream v ψ) (hg : SmoothTest univ g) :
    (∫ y, curlTerm (v y) (ζ * g) y) =
      ∫ y, curlTerm (tilde ζ v ψ y) g y - q ζ v ψ y * g y := by
  have ha := integrable_curlTerm hs (hz.mul_test hg)
  have he := curl_correction hz hs hg.1
  have hb := ha.sub' he.1
  simp only [sub_sub_cancel] at hb
  exact sub_eq_zero.mp ((integral_sub ha hb).symm.trans he.2)

theorem Mask.curl_integrable (hz : Mask ζ) (hs : Stream v ψ) :
    Integrable (fun y => curlTerm (v y) ζ y) :=
  integrable_finsetSum _ fun i _ =>
    (hs.localU i).integrable_smul_right_of_hasCompactSupport (smooth_Dx hz.smooth i).continuous
      (hz.Dx_test i).2.1

theorem mean_correction (hz : Mask ζ) (hs : Stream v ψ) :
    ZeroIntegral (fun y => q ζ v ψ y + curlTerm (v y) ζ y) := by
  convert (hs.ibp 0 (hz.Dx_test 0)).add (hs.ibp 1 (hz.Dx_test 1)) using 1
  funext y
  simp [defect, q, curlTerm, Δs, Fin.sum_univ_two]
  ring

theorem q_integrable (hz : Mask ζ) (hs : Stream v ψ) : Integrable (q ζ v ψ) := by
  have he := (mean_correction hz hs).1.sub' (hz.curl_integrable hs)
  simpa only [add_sub_cancel_right] using he

theorem mean_eq (hz : Mask ζ) (hs : Stream v ψ) :
    (∫ y, q ζ v ψ y) = -(∫ y, curlTerm (v y) ζ y) :=
  eq_neg_of_add_eq_zero_left ((integral_add (q_integrable hz hs)
    (hz.curl_integrable hs)).symm.trans (mean_correction hz hs).2)

end Finn.Vorticity
