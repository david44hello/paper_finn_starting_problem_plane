-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneHeatDiv
public import Finn.KernelExplicit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

open KernelSpace PlaneHelmholtz Representation.Oseen

theorem PlaneHelmholtz.perpendicular {u w v : Field}
    (hw : MemLp w 2 volume) (hu : MemLp u 2 volume)
    (he : u =ᵐ[volume] project hw) (hv : MemLp v 2 volume) (hs : Solenoidal univ v) :
    Integrable (fun y => inner ℝ (w y - u y) (v y)) ∧
    (∫ y, inner ℝ (w y - u y) (v y)) = 0 := by
  have h := fluid.inner_starProjection_left_eq_right (hv.toLp v) (hw.toLp w)
  rw [Submodule.starProjection_eq_self_iff.mpr (pack_mem hv hs), test_inner, test_inner] at h
  refine ⟨Tested.integrable_inner (hw.sub hu) hv, ?_⟩
  simp only [inner_sub_left]
  rw [integral_sub (Tested.integrable_inner hw hv) (Tested.integrable_inner hu hv), sub_eq_zero]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with y hy
    rw [hy]
  · apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy]
    rfl

/-- At every positive lag and every displacement the spatial integral
is the orthogonal projection of the divergence of the transported heat
flow. The space-time estimate uses the one-sided extension of the speed
by one for negative times. -/
theorem lemma8_projected :
    ∃ L : HeatKernel, ProjectedKernelBound L 2816 ∧
    (∀ τ : ℝ, 0 < τ → ∀ d : Plane, ∀ F : Force, MemLp F 2 volume →
      let u : Field := fun y => ∫ z, L τ (y-z-d) (F z)
      let w := PlaneHelmholtz.heatDiv τ d F
      (∀ᵐ y : Plane, Integrable (fun z => L τ (y-z-d) (F z))) ∧
      MemLp w 2 volume ∧ MemLp u 2 volume ∧ Solenoidal univ u ∧
      ∀ v : Field, MemLp v 2 volume → Solenoidal univ v →
        Integrable (fun y => inner ℝ (w y - u y) (v y)) ∧
        (∫ y, inner ℝ (w y - u y) (v y)) = 0) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ h, Start h → ∀ f : Stress, MemLp (Function.uncurry f) 2 volume →
      ExistsPotential h L f ∧
      MemLp (Function.uncurry fun t y => (wake y)⁻¹ •
        potential h L f t y) 2 volume ∧
      eLpNorm (Function.uncurry fun t y => (wake y)⁻¹ •
        potential h L f t y) 2 volume ≤
          ENNReal.ofReal A * eLpNorm (Function.uncurry f) 2 volume := by
  refine ⟨divergence, projected, ?_, ?_⟩
  · intro τ ht d F hf
    have ha := abs_applied ht d hf
    exact ⟨ha.ae_integrable,heatDiv_mem ht d hf,ha.memLp,solenoidal_applied ht d hf,
      fun _ hv hs => perpendicular _ ha.memLp (applied_project ht d hf) hv hs⟩
  · obtain ⟨A,hA,h⟩ := lemma8_eLpNorm 2816 (by norm_num)
    exact ⟨A,hA,fun _ hh => h _ hh divergence projected⟩

end Finn
