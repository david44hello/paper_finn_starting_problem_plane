-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.BiotCurl
public import Finn.FarSource
public import Finn.Lift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.EnergyInitial

open Vorticity FarSource Finn.Representation

/-! The initial velocity in Section 6 is the cut velocity minus the
Biot–Savart field of the centered error, both at time zero. The constant
depends on the fixed mask and the spatial operator norms. -/

def field (P : EnergyData) (ζ ρ : Scalar) (ψ : ℝ → Scalar) :=
  cutVelocity ζ P.z ψ 0 - biot (q' ζ ρ P.z ψ 0)

def constant (ζ : Scalar) (S C : ℝ≥0∞) :=
  (1 + rotationCost ζ 2 2 S + Biot.C2 * C).toReal

variable {P : EnergyData} {K : Set Plane} {ζ ρ : Scalar} {ψ : ℝ → Scalar}
  {B : Flow} {S C : ℝ≥0∞}

theorem mem (hr : EnergyResult K P ζ ρ ψ B S C) :
    MemLp (field P ζ ρ ψ) 2 volume :=
  hr.initialMem.sub (Biot.mem_two hr.initialError.error hr.initialError.meanZero)

theorem bound (hr : EnergyResult K P ζ ρ ψ B S C) (hC : C < ⊤) :
    eLpNorm (field P ζ ρ ψ) 2 volume ≤
      ENNReal.ofReal (constant ζ S C) * eLpNorm P.z₀ 2 (dx (exterior K P.a)) := by
  have hb := ENNReal.add_lt_top.mpr ⟨hr.initialConstant, ENNReal.mul_lt_top Biot.C2_lt hC⟩
  rw [constant, ENNReal.ofReal_toReal hb.ne, add_mul, mul_assoc Biot.C2]
  exact (eLpNorm_sub_le one_le_two).trans (add_le_add hr.initialLe
    (Biot.l2 hr.initialError.error hr.initialError.meanZero))

theorem cut_solenoidal (hK : Body K) (hp : P.Valid K) (hz : Mask ζ)
    (hs : Potential 2 S (P.z 0) (ψ 0)) :
    Solenoidal univ (cutVelocity ζ P.z ψ 0) := by
  have ho := outside_exterior hK hp.1
  have hu := energy_velocity hp (left_mem_Icc.mpr hp.2.2.1.le)
  rw [← extend_cutVelocity hz ho]
  exact tilde_solenoidal hz (hs.stream ho (Tested.measurable_exterior hK _) one_le_two hu)

theorem datum (hK : Body K) (hp : P.Valid K) (hs : Potential 2 S (P.z 0) (ψ 0))
    (hr : EnergyResult K P ζ ρ ψ B S C) :
    Datum univ (field P ζ ρ ψ) := by
  have hu : Datum univ (cutVelocity ζ P.z ψ 0) :=
    ⟨hr.initialMem.restrict _, cut_solenoidal hK hp hr.mask hs⟩
  have hv : Datum univ (biot (q' ζ ρ P.z ψ 0)) :=
    ⟨(Biot.mem_two hr.initialError.error hr.initialError.meanZero).restrict _,
      Biot.solenoidal hr.initialError.error.support hr.initialError.meanZero.1⟩
  exact ⟨(mem hr).restrict _, by
    simpa only [field, neg_one_smul, ← sub_eq_add_neg] using!
      Lift.solenoidal_add_smul hu hv (-1)⟩

end Finn.EnergyInitial
