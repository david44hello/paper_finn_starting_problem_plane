-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! Lemma 5, pressure removal through the mean correction.

* `pressure_removal` and `cut_equation` use only Momentum and the geometry.
* `stream_equation`, `mean_identity` and `w_equation` need only first-order
  weak streams on almost every time slice.
* `lemma5` packages the joint integrals, separated mean identity and
  slice conclusions under the stronger classical stream input.

* `Mask.derivatives` supplies one constant for `bound_b₀`, `bound_b₁`,
  `bound_b₂` and `bound_q` on the band. `tilde_memLp` gives L⁴ membership.

The divergence primitive in `positive_equation` is an explicit input.
No representation formula or whole-plane uniqueness is assumed here. -/

theorem outside_exterior {K : Set Plane} (hK : Body K) {a : ℝ} (ha : a ∈ Ioc 0 (1/4)) :
    outside ⊆ exterior K a := by
  have he : exterior (Geometry.closedDisk 1) a ⊆ exterior K a := by
    apply compl_subset_compl.mpr
    exact image_mono fun y hy => show radius y ≤ 1 from le_of_lt (hK.2.1 hy)
  rw [Geometry.exterior_closedDisk _ ha.1, mul_one] at he
  exact fun y hy => he (show ¬radius y ≤ a from
    not_le.mpr (lt_of_le_of_lt (ha.2.trans (by norm_num : (1/4:ℝ) ≤ 1)) hy))

/-- All slice conclusions for use with source estimates. The common compact
set for centered terms is the union of the derivative band and supp ρ. -/
structure SliceResult (ζ ρ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress)
    (ψ : ℝ → Scalar) (t : ℝ) : Prop where
  solenoidal : Solenoidal univ (cutVelocity ζ v ψ t)
  far : ∀ y, 11/8 < radius y → cutVelocity ζ v ψ t y = v t y
  gradient : ∀ i g, SmoothTest univ g →
    ZeroIntegral (defect (cutVelocity ζ v ψ t) (ζ * ψ t) i g)
  curl : ∀ g, SmoothTest univ g →
    (∫ y, curlTerm (v t y) (ζ * g) y) =
      ∫ y, curlTerm (cutVelocity ζ v ψ t y) g y - cutError ζ v ψ t y * g y
  qSupport : tsupport (cutError ζ v ψ t) ⊆ band
  zeroSupport : tsupport (b₀ ζ h v F t) ⊆ band
  firstSupport : ∀ i, tsupport (b₁ ζ h v F i t) ⊆ band
  secondSupport : ∀ i j, tsupport (b₂ ζ v i j t) ⊆ band
  qCentered : ZeroIntegral (q' ζ ρ v ψ t)
  sourceCentered : ZeroIntegral (b₀' ζ ρ h v F t)
  qCenteredSupport : tsupport (q' ζ ρ v ψ t) ⊆ band ∪ tsupport ρ
  sourceCenteredSupport : tsupport (b₀' ζ ρ h v F t) ⊆ band ∪ tsupport ρ

/-- Tested equations and data for the subsequent representation argument. -/
structure CutSystem (I : Set ℝ) (ζ ρ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress)
    (ψ : ℝ → Scalar) : Prop where
  mask : Mask ζ
  bump : UnitBump ρ
  compact : IsCompact (band ∪ tsupport ρ)
  inside : band ∪ tsupport ρ ⊆ annulus
  slices : ∀ t ∈ I, SliceResult ζ ρ h v F ψ t
  cut : ∀ f, ScalarTest I f → Vanishes (cutBalance ζ h v F f)
  stream : ∀ f, ScalarTest I f → Vanishes (streamBalance ζ h v F ψ f)
  mean : ∀ η, TimeTest I η →
    Integrable (fun t => η t * gHat ζ h v F t) ∧
    Integrable (fun t => deriv η t * m ζ v ψ t) ∧
    (∫ t, η t * gHat ζ h v F t) = ∫ t, deriv η t * m ζ v ψ t
  corrected : ∀ f, ScalarTest I f → IteratedZero (wBalance ζ ρ h v F ψ f)
  positive : ∀ B : Flow, (∀ᵐ t : ℝ, t ∈ I → DivPrimitive (b₀' ζ ρ h v F t) (B t)) →
    ∀ f, ScalarTest I f → IteratedZero (positiveBalance ζ ρ h v F ψ B f)

variable {Ω : Set Plane} {I : Set ℝ} {ζ ρ : Scalar} {h : ℝ → ℝ}
  {v : Flow} {F : Stress} {ψ : ℝ → Scalar}

theorem cut_system (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hh : Continuous h)
    (hz : Mask ζ) (hr : UnitBump ρ) (hs : ∀ t ∈ I, Stream (v t) (ψ t))
    (hl : LocalStreamData v ψ)
    (hF : ∀ t ∈ I, ∀ i j, LocallyIntegrable (fun y => A (F t y) i j) volume) :
    CutSystem I ζ ρ h v F ψ := by
  have hw : Streams I v ψ := ae_of_all _ hs
  refine ⟨hz, hr, compact_band.union hr.1.2.1, union_subset band_subset hr.1.2.2,
    ?_, fun _ => cut_equation hm ho hz, fun _ => stream_equation_joint hm ho hz hw hl hh,
    fun _ => mean_split hm ho hz hw hl, fun _ => w_equation hm ho hz hr hw,
    fun _ hB _ => positive_equation hm ho hz hr hw hB⟩
  intro t ht
  have ht' := hs t ht
  exact ⟨tilde_solenoidal hz ht', fun _ => hz.outer_tilde _ _,
    fun i _ => cut_stream hz ht' i, fun _ => cut_curl hz ht',
    hz.support_q _ _, hz.support_b₀ h v F t, fun i => hz.support_b₁ h v F i t,
    fun i j => hz.support_b₂ v i j t, q'_zero hz hr ht',
    b₀'_zero hr (b₀_integrable hz ht' (hF t ht)), centered_support (hz.support_q _ _),
    centered_support (hz.support_b₀ h v F t)⟩

/-- Classical input for the exterior stream, with uniform annular Poincaré
control. The potential and velocity may be extended by zero off the cylinder. -/
def ClassicalStreams (I : Set ℝ) (v : Flow) (ψ : ℝ → Scalar) : Prop :=
  LocalStreamData v ψ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ I, AnnularStream (v t) (ψ t) C

theorem lemma5 (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hh : Continuous h)
    (hs : ClassicalStreams I v ψ)
    (hF : ∀ t ∈ I, ∀ i j, LocallyIntegrable (fun y => A (F t y) i j) volume) :
    ∃ ζ ρ, CutSystem I ζ ρ h v F ψ := by
  obtain ⟨ζ, hz⟩ := exists_mask
  obtain ⟨ρ, hr⟩ := exists_unitBump
  obtain ⟨hl, _, _, ha⟩ := hs
  exact ⟨ζ, ρ, cut_system hm ho hh hz hr (fun t ht => (ha t ht).toStream) hl hF⟩

end Finn.Vorticity
