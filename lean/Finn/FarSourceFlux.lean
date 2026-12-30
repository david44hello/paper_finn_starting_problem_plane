-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! A spatial stream-function input independent of the body and the
linear problem. The flux condition is obtained from the zero normal trace
in Solenoidal. For the lifted problem, extend z rather than v by zero. -/

/-- Classical plane primitive with the annular normalization. Only its
weak gradient identity and the associated Poincaré inequality are used. -/
structure PlaneStreams (p r : ℝ≥0∞) where
  potential : Field → Scalar
  cost : ℝ≥0∞
  finite : cost < ⊤
  spec : ∀ u, MemLp u p volume → Solenoidal univ u → MemLp u r (dx annulus) →
    LocallyIntegrable (potential u) volume ∧
    (∀ i g, SmoothTest univ g → (∫ y, potential u y * Dx i g y) = ∫ y, U (u y) i * g y) ∧
    (∫ y, potential u y ∂dx annulus) = 0 ∧
    eLpNorm (potential u) r (dx annulus) ≤ cost * eLpNorm u r (dx annulus)

variable {K Ω : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
  {p r : ℝ≥0∞} {u v : Field} {s : ℝ}

theorem solenoidal_extend (hΩ : MeasurableSet Ω) (hu : Solenoidal Ω u) :
    Solenoidal univ (Ω.indicator u) := by
  intro g hg
  have he : (fun y => ∑ i, Ω.indicator u y i * Dx i g y) =
      Ω.indicator (fun y => ∑ i, u y i * Dx i g y) := by
    funext y
    by_cases hy : y ∈ Ω <;> simp [hy]
  rw [he, dx, Measure.restrict_univ, integral_indicator hΩ]
  exact hu g hg

theorem PlaneStreams.exterior (L : PlaneStreams p r) (hΩ : MeasurableSet Ω)
    (ho : outside ⊆ Ω) (hu : MemLp u p (dx Ω)) (hd : Solenoidal Ω u)
    (he : EqOn u v outside) (hv : MemLp v r (dx annulus)) :
    Potential r L.cost v (L.potential (Ω.indicator u)) := by
  have ha (y : Plane) (hy : y ∈ outside) : Ω.indicator u y = v y :=
    (indicator_of_mem (ho hy) _).trans (he hy)
  have hae : Ω.indicator u =ᵐ[dx annulus] v :=
    ae_restrict_of_forall_mem measurable_annulus fun y hy => ha y hy.1
  obtain ⟨hψ, hparts, _, hp⟩ := L.spec _ ((memLp_indicator_iff_restrict
    hΩ.nullMeasurableSet).mpr hu) (solenoidal_extend hΩ hd) (hv.ae_eq hae.symm)
  refine ⟨hψ, fun i g hg => ?_, hp.trans_eq (by rw [eLpNorm_congr_ae hae])⟩
  rw [hparts i g ⟨hg.1, hg.2.1, subset_univ _⟩]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ outside
  · simp [ha y hy]
  have hz : y ∉ tsupport g := fun h => hy (hg.2.2 h)
  simp [image_eq_zero_of_notMem_tsupport hz]

def linearStream (L : PlaneStreams 4 6) (K : Set Plane) (E : Field) (P : Trajectory) :
    ℝ → Scalar := fun s => L.potential ((exterior K P.a).indicator (P.z E s))

theorem linear_potential (L : PlaneStreams 4 6) (hK : Body K) (hE : Lift E)
    (hp : P.Solution K T E) (hs : s ∈ P.I) (hv : MemLp (P.v s) 6 (dx annulus)) :
    Potential 6 L.cost (P.v s) (linearStream L K E P s) := by
  refine L.exterior (Tested.measurable_exterior hK _) (outside_exterior hK hp.1)
    (Tested.z_memLp hE hp hs) (hp.2.2.2.2.2.1 s hs) ?_ hv
  intro y hy
  have he : y ∉ tsupport E := fun h => (show 1 < radius y from hy).not_ge
    (show radius y < 1 from hE.2.2.1 h).le
  simp [Trajectory.z, image_eq_zero_of_notMem_tsupport he]

def energyStream (L : PlaneStreams 2 2) (K : Set Plane) (P : EnergyData) : ℝ → Scalar :=
  fun s => L.potential ((exterior K P.a).indicator (P.z s))

theorem energy_potential (L : PlaneStreams 2 2) (hK : Body K) {P : EnergyData}
    (hp : P.Valid K) (hs : s ∈ Icc 0 P.T) :
    Potential 2 L.cost (P.z s) (energyStream L K P s) :=
  L.exterior (Tested.measurable_exterior hK _) (outside_exterior hK hp.1)
    (energy_velocity hp hs) (hp.2.2.2.2.2.2.2.1 s hs) (fun _ _ => rfl)
    ((energy_velocity hp hs).mono_measure (Measure.restrict_mono_set volume (annulus_sub hK hp.1)))

end Finn.FarSource
