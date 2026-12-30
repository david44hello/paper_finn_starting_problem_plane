-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneUnique
public import Finn.PlaneBase

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneHelmholtz

open Vorticity PlaneBase
open scoped InnerProductSpace
variable {u v : Field} {g : Scalar}

abbrev H := Lp Vec 2 (volume : Measure Plane)

theorem test_mem (hg : SmoothTest univ v) : MemLp v 2 volume :=
  hg.1.continuous.memLp_of_hasCompactSupport hg.2.1

def gradients : Set H :=
  {x | ∃ (g : Scalar) (hg : SmoothTest univ g),
    x = (test_mem (test_gradient hg)).toLp (gradient g)}

/-- The Hilbert subspace of fields orthogonal to all compact test gradients. -/
def fluid : Submodule ℝ H := (Submodule.span ℝ gradients)ᗮ

instance : CompleteSpace fluid :=
  (Submodule.span ℝ gradients).isClosed_orthogonal.completeSpace_coe

theorem test_inner (x : H) (hv : MemLp v 2 volume) :
    inner ℝ (hv.toLp v) x = ∫ y, inner ℝ (x y) (v y) := by
  rw [real_inner_comm,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp] with y hy
  rw [hy]

theorem mem_fluid (x : H) : x ∈ fluid ↔ Solenoidal univ x := by
  constructor
  · intro hx φ hφ
    have h := hx _ (Submodule.subset_span
      (show (test_mem (test_gradient hφ)).toLp (gradient φ) ∈ gradients from ⟨φ,hφ,rfl⟩))
    simpa only [test_inner, dot_gradient, dx, Measure.restrict_univ] using h
  · intro hs y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨φ,hφ,rfl⟩ := hy
      simpa only [test_inner, dot_gradient, dx, Measure.restrict_univ] using hs φ hφ
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c y _ hy => rw [real_inner_smul_left, hy, mul_zero]

theorem pack_mem (hu : MemLp u 2 volume) (hs : Solenoidal univ u) :
    hu.toLp u ∈ fluid := by
  apply (mem_fluid _).mpr
  intro φ hφ
  rw [← hs φ hφ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hu.coeFn_toLp] with y hy
  rw [hy]

/-- The actual orthogonal projection on the whole plane. The input is
a velocity belonging to L², with any choice of spatial representative. -/
def project (hu : MemLp u 2 volume) : H := fluid.starProjection (hu.toLp u)

theorem curl_project (hu : MemLp u 2 volume) (hg : SmoothTest univ g) :
    (∫ y, curlTerm (project hu y) g y) = ∫ y, curlTerm (u y) g y := by
  have hm := test_mem (test_rotated hg)
  have he := pack_mem hm (Geometry.datum_streamVelocity hg).2
  simp only [curlTerm_eq]
  rw [← test_inner _ hm, project, ← fluid.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr he, test_inner]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with y hy
  rw [hy]

/-- A spatial curl identity is sufficient to identify the orthogonal
projection. Uniqueness here depends on integrability at infinity. -/
theorem project_eq (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hs : Solenoidal univ v)
    (hc : ∀ g, SmoothTest univ g →
      (∫ y, curlTerm (v y) g y) = ∫ y, curlTerm (u y) g y) :
    v =ᵐ[volume] project hu := by
  refine PlaneUnique.ae_eq_of_curl one_le_two (by norm_num) hv (Lp.memLp _) hs
    ((mem_fluid _).mp (fluid.starProjection_apply_mem _)) ?_
  exact fun _ hg => (hc _ hg).trans (curl_project hu hg).symm

end Finn.PlaneHelmholtz
