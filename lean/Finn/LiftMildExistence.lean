-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildResponse

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

open EnergyTest RestEnergy

variable {K Ω : Set Plane} {h : Speed} {E : Field} {a l : ℝ} {F : Stress}
  {z w b φ : Flow}

private theorem start_left (hh : Start h) : Tendsto (drive h hh) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun t ht => (hh.2.2.1 t ht).symm)

theorem probability (hh : Start h) : IsProbabilityMeasure (drive h hh).measure := by
  have hr : Tendsto (drive h hh) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht => (hh.2.2.2 t ht).symm)
  exact ⟨by rw [StieltjesFunction.measure_univ _ (start_left hh) hr, sub_zero,
    ENNReal.ofReal_one]⟩

theorem diffuse (hh : Start h) : NullSingletonClass (drive h hh).measure := by
  refine ⟨fun t => ?_⟩
  have hc : Continuous (drive h hh) := hh.1
  rw [StieltjesFunction.measure_singleton,
    (hc.continuousAt (x := t)).continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]

theorem positive (hh : Start h) : ∀ᵐ r ∂(drive h hh).measure, 0 < r := by
  rw [ae_iff, show {r : ℝ | ¬ 0 < r} = Iic 0 by ext; simp,
    StieltjesFunction.measure_Iic _ (start_left hh)]
  change ENNReal.ofReal (h 0 - 0) = 0
  rw [hh.2.2.1 0 le_rfl, sub_zero, ENNReal.ofReal_zero]

private theorem density_sum :
    density h (z + w) b F φ = density h z b F φ + density h w 0 0 φ := by
  funext p
  simp [density, inner_add_left, pair]
  ring

theorem density_diff :
    density h (z - w) b F φ = density h z b F φ - density h w 0 0 φ := by
  funext p
  simp [density, inner_sub_left, pair]
  ring

/-- The actual construction for any amplitude. The only solver invocation
is for the regular load. The second summand is an explicit integral of
single impulses against the Stieltjes measure of the prescribed speed. -/
theorem construct (hK : Body K) (hE : Lift E) (hs : Solver K) (hi : Impulses K)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : Start h) (hF : Load (exterior K a) F) (l : ℝ) :
    ∃ z U D, Regular (exterior K a) z ∧
      (∀ φ, Test (exterior K a) (Ioi 0) φ →
        Work (exterior K a) (density h z (bulk h l E) F φ) 0) ∧
      Kernel (exterior K a) h (l • E) U D ∧
      Linear (exterior K a) E h l F (z + response (drive h hh).measure U - wall h l E) := by
  have he : MemLp (l • E) 2 (dx (exterior K a)) :=
    ((Tested.lift_memLp hE).restrict _).const_smul _
  obtain ⟨z,hz,hreg⟩ := hs a ha h (speed_start hh) (bulk h l E) F
    (fun _ _ => bulk_mem hh hE) hF.local_two
  obtain ⟨U,D,hu⟩ := hi a ha h hh.1 (speed_start hh) _ he
  have : IsProbabilityMeasure (drive h hh).measure := probability hh
  have : NullSingletonClass (drive h hh).measure := diffuse hh
  have hp := (positive hh).mono fun _ hr => hr.le
  have hm : (drive h hh).measure univ ≤ 1 := prob_le_one
  refine ⟨z,U,D,hz,hreg,hu,linear_of_work hK hE hh
    (hz.add (hu.regular he hm hp)) ?_⟩
  intro φ hφ
  rw [density_sum]
  simpa only [zero_add] using (hreg φ hφ).add (hu.work he hm hh.1 hp φ hφ)

theorem existence (hK : Body K) (hE : Lift E) (hs : Solver K) (hi : Impulses K) :
    RestEnergy.Existence K E := by
  intro a ha h hh F hF
  obtain ⟨_,_,_,_,_,_,hv⟩ := construct hK hE hs hi ha hh hF 1
  exact ⟨_,hv⟩

end Finn.LiftMild
