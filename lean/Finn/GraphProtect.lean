-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.GraphPatch

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.GraphApprox


open scoped ContDiff
open Finn.Geometry
variable {B C Ω : Set Plane} {v : Field} {D : Force} {x z : Plane}

variable {ψ : Plane → ℝ}

private theorem derivative_zero (h : streamVelocity ψ x = 0) : fderiv ℝ ψ x = 0 := by
  have h₀ := congrArg (fun u : Vec => u 1) h
  have h₁ := congrArg (fun u : Vec => u 0) h
  simp [streamVelocity,Dx] at h₀ h₁
  apply ContinuousLinearMap.ext
  intro w
  have hw : w = w.1 • axis 0 + w.2 • axis 1 := by ext <;> simp [axis]
  calc
    _ = fderiv ℝ ψ x (w.1 • axis 0 + w.2 • axis 1) := congrArg (fderiv ℝ ψ x) hw
    _ = _ := by rw [map_add,map_smul,map_smul,h₀,h₁]; simp

/-- Equality persists near the segment because the support is closed. -/
private theorem constant_near (hψ : ContDiff ℝ ∞ ψ)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, x + t • z ∉ tsupport (streamVelocity ψ)) :
    ∀ᶠ y in 𝓝 x, ψ (y+z) = ψ y := by
  let S := {q : Plane × ℝ | q.1 + q.2 • z ∉ tsupport (streamVelocity ψ)}
  have ho : IsOpen S := (isClosed_tsupport (streamVelocity ψ)).isOpen_compl.preimage
    (show Continuous (fun q : Plane × ℝ => q.1 + q.2 • z) by fun_prop)
  have hs : {x} ×ˢ Icc (0:ℝ) 1 ⊆ S := by
    rintro ⟨w,t⟩ ⟨hw,ht⟩
    change w = x at hw
    subst w
    exact hz t ht
  obtain ⟨U,V,hU,_,h₁,h₂,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  filter_upwards [hU.mem_nhds (h₁ rfl)] with y hy
  let l := fun t : ℝ => y + t • z
  have hc : ContinuousOn (fun t => ψ (l t)) (Icc (0:ℝ) 1) :=
    (hψ.continuous.comp (by unfold l; fun_prop)).continuousOn
  have hd (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt (fun r => ψ (l r)) 0 (Ici t) t := by
    have h0 : l t ∉ tsupport (streamVelocity ψ) :=
      h (show (y,t) ∈ U ×ˢ V from ⟨hy,h₂ (Ico_subset_Icc_self ht)⟩)
    have hf := derivative_zero (image_eq_zero_of_notMem_tsupport h0)
    have hl : HasDerivAt l z t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const z).const_add y)
    have he := (hψ.differentiable (by simp) (l t)).hasFDerivAt.comp_hasDerivAt t hl
    rw [hf] at he
    exact he.hasDerivWithinAt
  simpa [l] using constant_of_has_deriv_right_zero hc hd 1 (right_mem_Icc.mpr zero_le_one)

namespace Patch
variable (p : Patch B)

def move (ψ : Plane → ℝ) (z : Plane) : Plane → ℝ :=
  fun y => ψ y + p.χ y * (ψ (y+z) - ψ y)

theorem smooth_move (hψ : ContDiff ℝ ∞ ψ) (z : Plane) : ContDiff ℝ ∞ (p.move ψ z) :=
  hψ.add (p.smooth.1.mul ((hψ.comp (contDiff_id.add contDiff_const)).sub hψ))

private theorem off_of_eq {φ : Plane → ℝ} (h : φ =ᶠ[𝓝 x] ψ)
    (hx : x ∉ tsupport (streamVelocity ψ)) : x ∉ tsupport (streamVelocity φ) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [h.eventuallyEq_nhds,notMem_tsupport_iff_eventuallyEq.mp hx] with y he hy
  simp only [streamVelocity,Dx,he.fderiv_eq]
  exact hy

/-- The cutoff interpolates between a shift and the identity. Its
derivative is harmless where the entire segment has zero velocity. -/
theorem protect (hψ : ContDiff ℝ ∞ ψ)
    (hh : Disjoint (tsupport (streamVelocity ψ)) (p.keep C z)) :
    Disjoint (tsupport (streamVelocity (p.move ψ z))) C := by
  have hz (y : Plane) (hy : y ∈ p.keep C z) : y ∉ tsupport (streamVelocity ψ) :=
    fun h => disjoint_left.mp hh h hy
  refine disjoint_left.mpr fun y hs hy => ?_
  by_cases hcore : y ∈ p.core
  · have hshift := hz (y+z) (Or.inl (Or.inr ⟨y,⟨hy,p.core_support hcore⟩,rfl⟩))
    have he : p.move ψ z =ᶠ[𝓝 y] fun w => ψ (w+z) := by
      filter_upwards [p.opened.mem_nhds hcore] with w hw
      simp [move,p.one w hw]
    apply off_of_eq he _ hs
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have he' := (notMem_tsupport_iff_eventuallyEq.mp hshift).comp_tendsto
      (show Tendsto (fun w : Plane => w+z) (𝓝 y) (𝓝 (y+z)) from
        (continuous_id.add continuous_const).tendsto y)
    filter_upwards [he'] with w hw
    simp only [streamVelocity,Dx,fderiv_comp_add_right]
    exact hw
  have hy' : y ∈ C \ p.core := ⟨hy,hcore⟩
  have horig := hz y (Or.inl (Or.inl hy'))
  apply off_of_eq _ horig hs
  by_cases hχ : y ∈ tsupport p.χ
  · have eq := constant_near (x := y) (z := z) hψ fun t ht =>
      hz _ (Or.inr ⟨(y,t),⟨⟨hy',hχ⟩,ht⟩,rfl⟩)
    filter_upwards [eq] with w hw
    simp [move,hw]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hχ] with w hw
  simp [move,hw]

end Patch
end Finn.GraphApprox
