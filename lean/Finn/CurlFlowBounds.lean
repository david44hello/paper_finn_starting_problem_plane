-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CurlFlowCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.CurlFlow
open Vorticity FarSource Finn.Representation

/-! Spatial estimates and all-time solenoidality for the two applications. -/

variable {ζ ρ : Scalar} {v B : Flow} {ψ : ℝ → Scalar} {K Ω : Set Plane}
  {S C M : ℝ≥0∞} {s t : ℝ}

section Linear

variable {T : Evolution} {E : Field} {P : Trajectory}

theorem linear_four (hr : LinearResult K T E P ζ ρ ψ B C) (hs : s ∈ P.I) :
    MemLp (corrected ζ ρ P.v ψ s) 4 volume :=
  (hr.four s hs).sub (Biot.mem_four (hr.velocity s hs).error (hr.velocity s hs).meanZero)

theorem linear_solenoidal (hr : LinearResult K T E P ζ ρ ψ B C) (hs : s ∈ P.I) :
    Solenoidal univ (corrected ζ ρ P.v ψ s) :=
  solenoidal_of_system hr.toSystem hs (hr.four s hs) (by norm_num)

theorem linear_bound (hr : LinearResult K T E P ζ ρ ψ B C) (hs : s ∈ P.I) :
    eLpNorm (corrected ζ ρ P.v ψ s) 4 volume ≤
      eLpNorm (cutVelocity ζ P.v ψ s) 4 volume + Biot.C4 * (C * velocityNorm 6 P.v s) :=
  (eLpNorm_sub_le (by norm_num)).trans
    (add_le_add le_rfl (Biot.l4 (hr.velocity s hs).error (hr.velocity s hs).meanZero))

/-- Uniform up to and including the terminal time, with the same annulus
norm as the coefficient estimates. -/
theorem linear_uniform (hr : LinearResult K T E P ζ ρ ψ B C) (hC : C < ⊤)
    (ht : P.annulus t < ⊤) :
    (⨆ s ∈ P.I ∩ Iic t, eLpNorm (corrected ζ ρ P.v ψ s) 4 volume) < ⊤ := by
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hr.uniformFour t ht,
    ENNReal.mul_lt_top Biot.C4_lt (ENNReal.mul_lt_top hC ht)⟩)
  refine iSup₂_le fun s hs => (linear_bound hr hs.1).trans (add_le_add ?_ ?_)
  · exact le_biSup (fun r => eLpNorm (cutVelocity ζ P.v ψ r) 4 volume) hs
  exact mul_le_mul_right (mul_le_mul_right (annulus_le P hs.1 hs.2) _) _

end Linear

theorem two (hu : MemLp (cutVelocity ζ v ψ s) 2 volume)
    (hq : VelocityBounds ζ ρ v ψ s 2 M) :
    MemLp (corrected ζ ρ v ψ s) 2 volume ∧
    eLpNorm (corrected ζ ρ v ψ s) 2 volume ≤
      eLpNorm (cutVelocity ζ v ψ s) 2 volume + Biot.C2 * M :=
  ⟨hu.sub (Biot.mem_two hq.error hq.meanZero),
    (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl (Biot.l2 hq.error hq.meanZero))⟩

/-- The constant here is fixed by the mask, bump and Poincaré estimate.
This slice argument applies also at endpoints of the evolution interval. -/
theorem two_of_potential (hz : Mask ζ) (hr : UnitBump ρ) (hS : S < ⊤) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ {Ω : Set Plane} {v : Flow} {ψ : ℝ → Scalar} {s : ℝ},
      outside ⊆ Ω → MeasurableSet Ω → MemLp (v s) 2 (dx Ω) → Potential 2 S (v s) (ψ s) →
      MemLp (corrected ζ ρ v ψ s) 2 volume ∧
      Solenoidal univ (corrected ζ ρ v ψ s) ∧
      eLpNorm (corrected ζ ρ v ψ s) 2 volume ≤ A * eLpNorm (v s) 2 (dx Ω) := by
  obtain ⟨D, hD, hd⟩ := hz.derivatives
  have hc : Cutoff ζ D := ⟨hz, hD, hd⟩
  let L := (1 + bumpCost ρ 2) * rawCost D 2 2 S
  have hL : L < ⊤ := ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨by simp, bumpCost_lt hr one_le_two (by norm_num)⟩)
    (rawCost_lt two_two hS)
  refine ⟨1 + rotationCost ζ 2 2 S + Biot.C2 * L, ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨by simp, rotationCost_lt hz two_two hS⟩,
      ENNReal.mul_lt_top Biot.C2_lt hL⟩, ?_⟩
  intro Ω v ψ s ho hΩ hu hp
  have hsub := Measure.restrict_mono_set volume (show annulus ⊆ Ω from fun _ hy => ho hy.1)
  have ha : MemLp (v s) 2 (dx annulus) := hu.mono_measure hsub
  have hm := hp.mem one_le_two hS ha
  have ht := tilde_le hz ho hΩ two_two hu hm hp
  have hq := (raw_velocity hc two_two ha hm hp.poincare).correct hr one_le_two
  have hb := two (v := v) (ψ := ψ) (s := s) ht.1 hq
  have hv : Solenoidal univ (cutVelocity ζ v ψ s) := by
    rw [← extend_cutVelocity hz ho]
    exact tilde_solenoidal hz (hp.stream ho hΩ one_le_two hu)
  refine ⟨hb.1, ?_, hb.2.trans ?_⟩
  · intro g hg
    rw [dx, Measure.restrict_univ]
    exact (divergence ht.1 one_le_two hv hq.error.support hq.meanZero.1 hg).2
  have hn := eLpNorm_mono_measure (p := 2) (v s) hsub
  unfold L
  rw [add_mul (1 + rotationCost ζ 2 2 S), add_mul 1 (rotationCost ζ 2 2 S),
    one_mul, mul_assoc Biot.C2, mul_assoc (1 + bumpCost ρ 2)]
  exact add_le_add (ht.2.trans (add_le_add le_rfl (mul_le_mul_right hn _)))
    (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hn _) _) _)

section Energy

variable {P : EnergyData}

/-- Quantitative initial estimate with the constant of EnergyResult. -/
theorem energy_initial (hr : EnergyResult K P ζ ρ ψ B S C) :
    MemLp (corrected ζ ρ P.z ψ 0) 2 volume ∧
    eLpNorm (corrected ζ ρ P.z ψ 0) 2 volume ≤
      (1 + rotationCost ζ 2 2 S + Biot.C2 * C) * eLpNorm P.z₀ 2 (dx (exterior K P.a)) := by
  have hb := two hr.initialMem hr.initialError
  refine ⟨hb.1, hb.2.trans ?_⟩
  rw [add_mul, mul_assoc Biot.C2]
  exact add_le_add hr.initialLe le_rfl

/-- The equation uses the open interval. The spatial conclusions hold
on the closed interval, including the initial and final slices. -/
theorem energy_closed (hr : EnergyResult K P ζ ρ ψ B S C)
    (hK : Body K) (hp : P.Valid K) (hS : S < ⊤)
    (hψ : ∀ s ∈ Icc 0 P.T, Potential 2 S (P.z s) (ψ s)) :
    (∀ s ∈ Icc 0 P.T, MemLp (corrected ζ ρ P.z ψ s) 2 volume ∧
      Solenoidal univ (corrected ζ ρ P.z ψ s)) ∧
    (⨆ s ∈ Icc 0 P.T, eLpNorm (corrected ζ ρ P.z ψ s) 2 volume) < ⊤ := by
  obtain ⟨A,hA,ha⟩ := two_of_potential hr.mask hr.bump hS
  have hb (s : ℝ) (hs : s ∈ Icc 0 P.T) := ha (v := P.z) (ψ := ψ) (s := s)
    (outside_exterior hK hp.1) (Tested.measurable_exterior hK _) (energy_velocity hp hs) (hψ s hs)
  refine ⟨fun s hs => ⟨(hb s hs).1, (hb s hs).2.1⟩,
    lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hA hp.2.2.2.2.2.1.2.1)⟩
  exact iSup₂_le fun s hs => (hb s hs).2.2.trans (mul_le_mul_right
    (le_biSup (fun r => eLpNorm (P.z r) 2 (dx (exterior K P.a))) hs) _)

end Energy
end Finn.CurlFlow
