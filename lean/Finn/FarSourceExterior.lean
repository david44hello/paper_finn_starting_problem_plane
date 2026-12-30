-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceCorrected

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Insensitivity to values assigned inside the body. We apply the weak
stream identities of Finn.Vorticity to a zero extension of the velocity.
Every coefficient and the cut velocity agree pointwise with the original
formulas, including at arbitrary times. -/

/-- Weak primitive only on the exterior of the unit disk, with the
annular Poincaré estimate. No local integrability of u inside the body. -/
structure Potential (r S : ℝ≥0∞) (u : Field) (φ : Scalar) : Prop where
  localψ : LocallyIntegrable φ volume
  parts : ∀ i g, SmoothTest outside g → (∫ y, φ y * Dx i g y) = ∫ y, U (u y) i * g y
  poincare : eLpNorm φ r (dx annulus) ≤ S * eLpNorm u r (dx annulus)

variable {Ω : Set Plane} {I : Set ℝ} {p r S : ℝ≥0∞} {ζ ρ φ : Scalar}
  {u : Field} {h : Speed} {v : Flow} {F : Stress} {ψ : ℝ → Scalar}

def extend (Ω : Set Plane) (v : Flow) : Flow := fun s => Ω.indicator (v s)

theorem extend_momentum (hm : Momentum Ω I h v F) (hΩ : MeasurableSet Ω) :
    Momentum Ω I h (extend Ω v) F := by
  intro f hf
  let μ := (volume : Measure ℝ).prod (dx Ω)
  let terms (w : Flow) (x : ST) :=
    inner ℝ (w x.1 x.2) (deriv (fun t => f t x.2) x.1 +
      h x.1 • Dx 0 (f x.1) x.2 + lap (f x.1) x.2) - pair (F x.1 x.2) (grad (f x.1) x.2)
  have hh : ∀ᵐ x ∂μ, x.2 ∈ Ω :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hΩ)
  have he : terms v =ᵐ[μ] terms (extend Ω v) := by
    filter_upwards [hh] with x hx
    simp [terms, extend, hx]
  exact ⟨(hm f hf).1.congr he, (integral_congr_ae he.symm).trans (hm f hf).2⟩

theorem Potential.stream (hs : Potential r S u φ) (ho : outside ⊆ Ω)
    (hΩ : MeasurableSet Ω) (hp : 1 ≤ p) (hu : MemLp u p (dx Ω)) :
    Stream (Ω.indicator u) φ := by
  have hv : MemLp (Ω.indicator u) p volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hu
  refine ⟨hs.localψ, fun i => ?_, fun i g hg => (hs.parts i g hg).trans ?_⟩
  · exact (hv.of_le (measurable_U hv.aestronglyMeasurable i)
      (ae_of_all _ fun y => U_bound _ i)).locallyIntegrable hp
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Ω
    · simp [hy]
    have he : y ∉ tsupport g := fun h => hy (ho (hg.2.2 h))
    simp [image_eq_zero_of_notMem_tsupport he]

theorem extend_cutVelocity (hz : Mask ζ) (ho : outside ⊆ Ω) :
    cutVelocity ζ (extend Ω v) ψ = cutVelocity ζ v ψ := by
  funext s y
  by_cases hy : y ∈ Ω
  · simp [cutVelocity, tilde, extend, hy]
  have he := hz.inner y ((le_of_not_gt fun h => hy (ho h)).trans (by norm_num))
  simp [cutVelocity, tilde, he]

theorem extend_curl (hz : Mask ζ) (ho : outside ⊆ Ω) {g : Scalar}
    (hg : SmoothTest univ g) (s : ℝ) :
    (∫ y, curlTerm (extend Ω v s y) (ζ * g) y) = ∫ y, curlTerm (v s y) (ζ * g) y := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Ω
  · simp [extend, hy]
  have hh : y ∉ tsupport (ζ * g) := fun h => hy (ho ((hz.mul_test hg).2.2 h))
  simp [curlTerm, Dx, fderiv_of_notMem_tsupport ℝ hh]

private theorem extend_band (ho : outside ⊆ Ω) (a : Flow → ℝ → Scalar)
    (ha : ∀ w s, tsupport (a w s) ⊆ band)
    (he : ∀ w w' : Flow, ∀ s y, w s y = w' s y → a w s y = a w' s y) :
    a (extend Ω v) = a v := by
  funext s y
  by_cases hy : y ∈ Ω
  · exact he _ _ _ _ (indicator_of_mem hy _)
  have hn (w : Flow) : y ∉ tsupport (a w s) :=
    fun h => hy (ho (band_subset (ha w s h)).1)
  rw [image_eq_zero_of_notMem_tsupport (hn _), image_eq_zero_of_notMem_tsupport (hn v)]

theorem extend_error (hz : Mask ζ) (ho : outside ⊆ Ω) :
    cutError ζ (extend Ω v) ψ = cutError ζ v ψ :=
  extend_band ho (fun w => cutError ζ w ψ) (fun w s => hz.support_q (w s) (ψ s))
    (fun _ _ _ _ h => by simp only [cutError, q, h])

theorem extend_zero (hz : Mask ζ) (ho : outside ⊆ Ω) :
    b₀ ζ h (extend Ω v) F = b₀ ζ h v F :=
  extend_band ho (fun w => b₀ ζ h w F) (fun w => hz.support_b₀ h w F)
    (fun _ _ _ _ h => by simp only [b₀, h])

theorem extend_first (hz : Mask ζ) (ho : outside ⊆ Ω) (i : Fin 2) :
    b₁ ζ h (extend Ω v) F i = b₁ ζ h v F i :=
  extend_band ho (fun w => b₁ ζ h w F i) (fun w => hz.support_b₁ h w F i)
    (fun _ _ _ _ h => by simp only [b₁, h])

theorem extend_second (hz : Mask ζ) (ho : outside ⊆ Ω) (i j : Fin 2) :
    b₂ ζ (extend Ω v) i j = b₂ ζ v i j :=
  extend_band ho (fun w => b₂ ζ w i j) (fun w => hz.support_b₂ w i j)
    (fun _ _ _ _ h => by simp only [b₂, h])

theorem extend_mass (hz : Mask ζ) (ho : outside ⊆ Ω) :
    m ζ (extend Ω v) ψ = m ζ v ψ := by
  funext s
  change (∫ y, cutError ζ (extend Ω v) ψ s y) = ∫ y, cutError ζ v ψ s y
  rw [extend_error hz ho]

theorem mass_annulus (hz : Mask ζ) (ho : outside ⊆ Ω) {s : ℝ}
    (hs : Stream (extend Ω v s) (ψ s)) :
    m ζ v ψ s = -(∫ y, curlTerm (v s y) ζ y ∂dx annulus) := by
  rw [← extend_mass hz ho, m, mean_eq hz hs]
  congr 1
  have hh (y : Plane) (hy : y ∉ annulus) : curlTerm (extend Ω v s y) ζ y = 0 := by
    obtain ⟨_, he⟩ := hz.const_off (fun h => hy (band_subset h))
    simp [curlTerm, fun i => (Dx_zero he i).eq_of_nhds]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hh]
  exact integral_congr_ae (ae_restrict_of_forall_mem measurable_annulus fun y hy => by
    simp [extend, ho (show y ∈ outside from hy.1)])

theorem extend_w (hz : Mask ζ) (ho : outside ⊆ Ω) (f : Probe) :
    wBalance ζ ρ h (extend Ω v) F ψ f = wBalance ζ ρ h v F ψ f := by
  funext x
  simp only [wBalance, wTerm, q', b₀', extend_mass hz ho, extend_error hz ho,
    extend_cutVelocity hz ho, extend_zero hz ho, extend_first hz ho, extend_second hz ho]

theorem extend_positive (hz : Mask ζ) (ho : outside ⊆ Ω) (B : Flow) (f : Probe) :
    positiveBalance ζ ρ h (extend Ω v) F ψ B f = positiveBalance ζ ρ h v F ψ B f := by
  funext x
  simp only [positiveBalance, wTerm, q', b₁', b₂', extend_mass hz ho, extend_error hz ho,
    extend_cutVelocity hz ho, extend_first hz ho, extend_second hz ho]

end Finn.FarSource
