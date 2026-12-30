-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneHelmholtz
public import Finn.PlaneKernel
public import Finn.PlaneEnergyBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneHelmholtz

open Vorticity PlaneBase PlaneEnergy Representation.Oseen Adjoint Extension
variable {τ : ℝ} {F : Force} {u v : Field} {g : Scalar}

/-- Spatial integral in Lemma 8 for any positive delay and any displacement. -/
def applied (τ : ℝ) (d : Plane) (F : Force) : Field :=
  fun y => ∫ z, divergence τ (y-z-d) (F z)

def source (τ : ℝ) (d : Plane) (F : Force) (g : Scalar) : ℝ :=
  ∫ z, ∫ y, heatDensity τ (y-z-d) * forceTerm (F z) g y

theorem abs_applied (ht : 0 < τ) (d : Plane) (hf : MemLp F 2 volume) :
    Absolute volume (fun y z => divergence τ (y-z-d) (F z)) := by
  constructor
  · have hk : Measurable (fun p : Plane × Plane => (τ,p.1-p.2-d)) :=
      measurable_const.prodMk ((measurable_fst.sub measurable_snd).sub measurable_const)
    have hev : Continuous fun p : (Tensor →L[ℝ] Vec) × Tensor => p.1 p.2 :=
      continuous_fst.clm_apply continuous_snd
    exact hev.comp_aestronglyMeasurable ((measurable_divergence.comp hk).aestronglyMeasurable.prodMk
      hf.aestronglyMeasurable.comp_snd)
  · exact (third_le ht hf d (fun y z => divergence_le ht (y-z-d) (F z))).trans_lt
      (ENNReal.mul_lt_top (by finiteness)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

theorem solenoidal_applied (ht : 0 < τ) (d : Plane) (hf : MemLp F 2 volume) :
    Solenoidal univ (applied τ d F) := by
  intro φ hφ
  have he := (abs_applied ht d hf).fubini (test_mem (test_gradient hφ))
  simp only [dot_gradient] at he
  unfold applied
  rw [dx, Measure.restrict_univ, he]
  simp_rw [sub_sub]
  exact integral_eq_zero_of_ae (ae_of_all _ fun z =>
    (PlaneKernel.grad_divergence τ (z+d) hφ (F z)).2)

theorem curl_applied (ht : 0 < τ) (d : Plane) (hf : MemLp F 2 volume)
    (hg : SmoothTest univ g) :
    (∫ y, curlTerm (applied τ d F y) g y) = source τ d F g := by
  simp only [curlTerm_eq, applied, source]
  rw [(abs_applied ht d hf).fubini (test_mem (test_rotated hg))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp_rw [← curlTerm_eq, sub_sub]
  exact (PlaneKernel.curl_divergence ht (z+d) hg (F z)).2.2

end Finn.PlaneHelmholtz
