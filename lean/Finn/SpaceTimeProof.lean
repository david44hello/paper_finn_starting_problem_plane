-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.GraphFinish
public import Finn.StreamSolver
public import Finn.CenteredProof
public import Finn.PlaneLaws
public import Finn.PlaneGradient
public import Finn.HeatBalanceProof
public import Finn.Poincare
public import Finn.Split
public import Finn.Extension
public import Finn.EnergyTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-- The energy identity on every rescaled exterior. Smooth solenoidal
approximation in the graph norm supplies the spatial testing step. -/
theorem testing {K : Set Plane} (hK : Body K) : EnergyTest.Testing K :=
  EnergyVariational.testing_of_graphDensity (fun _ ha => GraphApprox.density hK ha.1)

/-- Lemma 9 for the weakly continuous energy representative. -/
theorem lemma9 {K : Set Plane} (hK : Body K) : SpaceTimeEstimate K := by
  have hL := Representation.Oseen.projected
  have hC : (0:ℝ) ≤ 2816 := by norm_num
  obtain ⟨_,hl⟩ := StreamBuild.solver (p := 2) (r := 2) (by norm_num) (by norm_num) (by finiteness)
  obtain ⟨_,hb⟩ := RingDiv.solver (q := 2) (by norm_num) (by finiteness)
  obtain ⟨D,F,hD,hF,hs⟩ := EnergyBridge.estimates hK hL.1
    (WholeEnergy.inputs hK PlaneForce.energyLaw hl hb
      ⟨fun _ hu => HeatBalanceProof.heatBalance hu,PlaneGradient.projectedGradient⟩)
  have hrep := Extension.representation_of_projectedGradient hK hC hL hD hs
  obtain ⟨B,hB,hd⟩ := Split.decomposition hC hL (by positivity) hrep
  obtain ⟨A,hA,hp⟩ := CenteredProof.exists_centeredBound
  exact Poincare.spaceTimeEstimate hK hB hd zero_le_one
    (EnergyTest.poincare_energyBound (testing hK)) hA hp

end Finn
