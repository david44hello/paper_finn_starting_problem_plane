-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Rest
public import Finn.VolterraAdjoint
public import Finn.ContinuationFinish
public import Finn.DuhamelForward
public import Finn.DuhamelTrace
public import Finn.OperatorTime
public import Finn.DualMild
public import Finn.KernelProjection
public import Finn.FarBridge
public import Finn.SteadyPass
public import Finn.Lift
public import Finn.LiftMild
public import Finn.Difference
public import Finn.Translate
public import Finn.Weak
public import Finn.CapacityEnergy
public import Finn.SmallMass
public import Finn.LinearApply
public import Finn.ScaleProof
public import Finn.Poincare
public import Finn.CenteredProof
public import Finn.EnergyVariational
public import Finn.AnalyticDomains
public import Finn.StreamSolver
public import Finn.Split
public import Finn.CapacityMask
public import Finn.CapacityGaussian
public import Finn.Smoothing
public import Finn.WindowInputs
public import Finn.Extension
public import Finn.PlaneLaws
public import Finn.PlaneGradient
public import Finn.HeatBalanceProof
public import Finn.InitialPerturb
public import Finn.CriticalApply
public import Finn.CriticalTime
public import Finn.LinearTrace
public import Finn.CutoffDensity
public import Finn.Pairings
public import Finn.Tested
public import Finn.FreeLift
public import Finn.ProbeCompact
public import Finn.StationaryBoost
public import Finn.LateSelect
public import Finn.LateGradient
public import Finn.SpaceTimeProof
public import Finn.GraphVelocity
public import Finn.FiniteSolver
public import Finn.StokesPrimary
public import Finn.StokesDerivative
public import Finn.StokesEvaluation
public import Finn.MeasurableWindow
public import Finn.SpaceTimeWeak
public import Finn.EnergyUnique
public import Finn.PerturbationApply
public import Finn.SteadyScaling
public import Finn.MixedLocal
public import Finn.EnergyTest
public import Finn.TranslateLimit
public import Finn.LateRestart
public import Finn.RestartNormApply
public import Finn.RestartNormTranslate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn

open Finn.Representation.Oseen (J divergence)

/-! Dependencies of the nine numbered results. A hypothesis in one of the
records below is part of the statement, even if it is not needed in the
other branches. The final statements below derive these records from zero-speed data. -/

structure OperatorData (K : Set Plane) (T : Evolution) (P : Window.Projection)
    : Prop extends WindowInputs K T P where
  stokes_tests : DuhamelForward.StokesLaws K T
  stokes_velocity : DuhamelTrace.StokesVelocity K T
  stokes_gradient : DuhamelTrace.StokesGradient K T

/-- Remaining nonlinear, compactness, and stationary inputs. -/
structure NonlinearData (K : Set Plane) (T : Evolution) : Prop where
  analytic : ∀ a ∈ Ioc (0:ℝ) (1/4), Nonempty (SpatialEmbedding.Analytic (exterior K a) T a)
  steady_unique : SteadyScaling.Uniqueness K

variable {K : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}

theorem WindowInputs.preliminary (op : WindowInputs K T P) (hK : Body K) :
    Window.WeightedGradient K T :=
  VolterraBridge.weighted hK (op.stokes hK) (op.helmholtz hK) op.stokes_low (op.interior hK) op.low

theorem WindowInputs.duhamel (op : WindowInputs K T P) (hK : Body K) :
    Window.Formulas K T P :=
  VolterraTop.formulas hK (op.stokes hK) (op.helmholtz hK) op.stokes_low (op.interior hK) op.low
    (op.stokes_high hK) op.high

theorem window_from_operators (hK : Body K) (op : WindowInputs K T P) : Window K T :=
  Window.window_of_stokes (op.stokes hK) (op.helmholtz hK) (op.compose hK) (op.dual hK) (op.preliminary hK) (op.duhamel hK)

theorem OperatorData.spatial (op : OperatorData K T P) (hK : Body K) : MildWeak.SpatialLaws K T :=
  ⟨DuhamelForward.forward hK op.toWindowInputs op.stokes_tests,
    DuhamelTrace.projected (window_from_operators hK op.toWindowInputs) (op.dual hK) (op.stokes hK)
      (op.helmholtz hK) op.stokes_low op.low (Smoothing.projected_of_laws (op.project_test hK))
      op.stokes_velocity,
    DuhamelTrace.divergence hK (window_from_operators hK op.toWindowInputs) (op.dual hK) (op.stokes hK)
      (op.helmholtz hK) op.stokes_low (op.interior hK) op.low op.stokes_restart op.stokes_gradient⟩

theorem OperatorData.autonomous (op : OperatorData K T P) (hK : Body K)
    (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) (1/4)) : Translate.Autonomous K T a :=
  Operator.autonomous hK (window_from_operators hK op.toWindowInputs) (op.stokes hK) (op.helmholtz hK) (op.dual hK)
    (op.project_test hK) op.stokes_low (op.interior hK) op.low (op.stokes_high hK) op.high ha

theorem OperatorData.zeroMaps (op : OperatorData K T P) (hK : Body K) : LiftMild.ZeroMaps K T := by
  intro a ha h hh s t _ hst Ω
  obtain ⟨C,_,hw⟩ := window_from_operators hK op.toWindowInputs (t-s) (sub_pos.mpr hst)
    2 (by norm_num) 2 (by norm_num)
  have hw' := hw a ha h hh s t ⟨sub_pos.mpr hst, le_rfl⟩
  simp only [ENNReal.ofReal_ofNat] at hw'
  have hz : Solenoidal Ω 0 := by intro φ _; simp
  have zero {f : Field} (hf : eLpNorm f 2 (dx Ω) ≤ 0) : f =ᵐ[dx Ω] 0 :=
    (eLpNorm_eq_zero_iff two_ne_zero).mp (nonpos_iff_eq_zero.mp hf)
  refine ⟨zero ?_,zero ?_,?_⟩
  · simpa only [eLpNorm_zero,mul_zero] using (hw'.1 0 MemLp.zero hz).1
  · simpa [tensorNorm,matrixSize] using hw'.2 le_rfl 0 MemLp.zero
  · obtain ⟨D,_,hp⟩ := (op.helmholtz hK) 2 (by norm_num)
    simp only [ENNReal.ofReal_ofNat] at hp
    obtain ⟨hf,hs,hb⟩ := hp a ha 0 MemLp.zero
    refine (((op.project_test hK) a ha h hh s t hst).2 0 MemLp.zero).trans (zero ?_)
    simpa only [eLpNorm_zero,mul_zero] using
      ((hw'.1 _ hf hs).1.trans (mul_le_mul_right hb _))

theorem WindowInputs.adjoint (op : WindowInputs K T P) (hK : Body K)
    (hz : ReverseFlow.ZeroSolver K)
    (hm : ReverseFlow.StokesMild K T) : EnergyTest.AdjointEquation K T :=
  ReverseFlow.adjointEquation_of_stokes hK (op.stokes hK) (op.helmholtz hK) (op.compose hK) (op.dual hK)
    (op.preliminary hK) (op.duhamel hK) op.initial (op.interior hK).continuousSlices hz hm

theorem vanishing_from_operators (hK : Body K) (op : WindowInputs K T P)
    (hm : ReverseFlow.StokesMild K T) : VanishingBody K T :=
  Capacity.vanishingBody_of_energy hK (window_from_operators hK op) op.initial
    (EnergyTest.exteriorEnergy hK (testing hK) op.initial (op.adjoint hK (ReverseFlow.zeroSolver (FiniteSolver.solver hK)) hm))

theorem OperatorData.linearMild (op : OperatorData K T P) (hK : Body K)
    (ht : EnergyTest.Testing K) (hz : LiftMild.Solver K)
    (hm : ReverseFlow.StokesMild K T) (hden : ∀ a ∈ Ioc (0:ℝ) (1/4), DualMild.Density (exterior K a)) :
    RestartNorm.LinearMild K T :=
  DualMild.linearMild ht (window_from_operators hK op.toWindowInputs) (op.compose hK) (op.helmholtz hK)
    (op.dual hK) (op.project_test hK) op.initial (op.adjoint hK (ReverseFlow.zeroSolver hz) hm)
    (VolterraBridge.gradient hK (op.interior hK) (op.helmholtz hK) (op.project_test hK)) hden

theorem OperatorData.momentum (op : OperatorData K T P) (hK : Body K) (hE : Lift E) :
    FarBridge.MomentumLaw K T E :=
  MildWeak.momentumLaw_of_spatial hK hE (window_from_operators hK op.toWindowInputs) (op.helmholtz hK)
    (Smoothing.projected_of_laws (op.project_test hK)) (op.compose hK) (op.spatial hK)

theorem far_from_operators (hK : Body K) (hE : Lift E) (op : OperatorData K T P) :
    FarEstimate K T E := by
  obtain ⟨L,hl⟩ := StreamBuild.solver (p := 4) (r := 6) (by norm_num) (by norm_num) (by finiteness)
  obtain ⟨b,hb⟩ := RingDiv.solver (q := 3) (by norm_num) (by finiteness)
  have ht := LinearTrace.trace hK hE (window_from_operators hK op.toWindowInputs) (op.helmholtz hK)
    (op.project_test hK) (op.compose hK) (op.spatial hK)
  have hv := WholeLinear.finiteLaw hK hE ht PlaneForce.linearLaw hl hb
  exact FarBridge.estimate hK hE (window_from_operators hK op.toWindowInputs) (op.helmholtz hK)
    (Smoothing.projected_of_laws (op.project_test hK))
    ⟨op.momentum hK hE,L,b,J,2816,Representation.Oseen.bounds,hv⟩

/-- A common input for the construction of projected orbits and the
compactness argument on rings. -/
theorem OperatorData.operators (op : OperatorData K T P) (hK : Body K) :
    VolterraJoint.Operators K T P :=
  ⟨hK,op.stokes hK,op.helmholtz hK,op.compose hK,op.dual hK,op.project_test hK,
    op.stokes_low,op.interior hK,op.low,op.duhamel hK⟩

theorem compact_from_operators (hm : ReverseFlow.StokesMild K T)
    (hK : Body K) (hE : Lift E) (op : OperatorData K T P) :
    CompactEstimate K T E := by
  have hv := vanishing_from_operators hK op.toWindowInputs hm
  have hz := ReverseFlow.zeroSolver (FiniteSolver.solver hK)
  have htst := testing hK
  have hden : ∀ a ∈ Ioc (0:ℝ) (1/4), DualMild.Density (exterior K a) :=
    fun _ ha => GraphApprox.velocity hK ha.1
  have hb := Weak.pairing_bounds hK hE (window_from_operators hK op.toWindowInputs) hv
  have ht := Tested.testedIdentity_of_window hK hE (window_from_operators hK op.toWindowInputs) (op.helmholtz hK) (op.dual hK)
    (op.project_test hK) (ReverseFlow.adjointMeasurable (op.stokes hK) (op.helmholtz hK) (op.compose hK)
      (op.dual hK) (op.preliminary hK) (op.duhamel hK)) (FreeLift.freeLift hE)
  have A := op.operators hK
  have hp := VolterraJoint.projectedRegular A htst hz hm hden
  exact Probe.estimate A hE hv hp htst (op.spatial hK) hb ht

theorem linear_from_operators (hm : ReverseFlow.StokesMild K T)
    (hK : Body K) (hE : Lift E) (op : OperatorData K T P) : LinearEstimate K T E :=
  LinearApply.proposition7 hK hE (far_from_operators hK hE op)
    (compact_from_operators hm hK hE op)
    (Smoothing.alpha_lt_top hK hE (window_from_operators hK op.toWindowInputs) (op.helmholtz hK) (Smoothing.projected_of_laws (op.project_test hK)))
    (scaling_of_homogeneous hE (Operator.homogeneity hK (window_from_operators hK op.toWindowInputs) (op.compose hK)
      (op.helmholtz hK) (op.dual hK) (op.project_test hK) (fun _ ha => GraphApprox.velocity hK ha.1)))

/-- Deduction of Theorem 1 from the intermediate operator laws. -/
theorem start_from_operators (hK : Body K) (hE : Lift E) (op : OperatorData K T P)
    (hstm : ReverseFlow.StokesMild K T) (nl : NonlinearData K T) :
    StartingProblem K := by
  have A := op.operators hK
  have htst := testing hK
  have hden : ∀ a ∈ Ioc (0:ℝ) (1/4), DualMild.Density (exterior K a) :=
    fun _ ha => GraphApprox.velocity hK ha.1
  have solve := FiniteSolver.solver hK
  have hexist := Continuation.existence A htst solve hstm hden
  have hregP := VolterraJoint.projectedRegular A htst (ReverseFlow.zeroSolver solve)
    hstm hden
  have hlin := op.linearMild hK htst solve hstm hden
  have hg := Window.gradient_of_stokes (op.toWindowInputs.stokes hK) (op.helmholtz hK) (op.compose hK) (op.preliminary hK) (op.duhamel hK)
  have hd := Difference.differenceLaw_of_duality hE (window_from_operators hK op.toWindowInputs) hg (op.helmholtz hK) (op.dual hK) op.projected
  have hw := window_from_operators hK op.toWindowInputs
  have hreg := Holder.lateHolder_of_linear hK hE hw (op.helmholtz hK)
    (Smoothing.projected_of_laws (op.project_test hK)) (op.compose hK) hlin
    (fun a ha => SpatialEmbedding.powers (VolterraBridge.open_domain hK a) (nl.analytic a ha).some.estimates)
  have hclose := TranslateLimit.mildClosure hE hw
    (fun a ha s t hst => Difference.operators_of_duality hw hg (op.helmholtz hK) (op.dual hK) ha hst
      (op.projected a ha s t hst)) (op.autonomous hK) (RestartNorm.lateMild_of_linear hK hlin hE)
  have hcompact := SteadyPass.compactness hK hE (fun _ ha => TraceLimit.spatialTrace hK ha.1) hreg hclose
  have hfour := RestEnergy.localFour_of_window hK hE (window_from_operators hK op.toWindowInputs)
    (op.helmholtz hK) (Smoothing.projected_of_laws (op.project_test hK))
  have hprojected := hregP.of_spatial htst (op.spatial hK) hw (op.helmholtz hK)
    (Smoothing.projected_of_laws (op.project_test hK)) (op.compose hK)
  obtain ⟨hex,hrep⟩ := LiftMild.linear hK hE solve hlin hprojected (op.zeroMaps hK)
  have rest : RestInputs K T E :=
    ⟨⟨hex,hrep,hfour⟩,hcompact,hd,
      Translate.translationLaw hE (op.autonomous hK),
      SteadyPass.identify (op.momentum hK hE) (StationaryBoost.elliptic_direct hK hE),
      by
        intro a ha h hh u hu hm
        obtain ⟨d,D,C,hC,hd,hl,hz,hb⟩ := LateSelect.slices htst hK ha hE hh hu hm
        refine ⟨d,hd,hl,?_⟩
        intro σ U hU ht
        exact ⟨hU.1,hU.2.1,hU.2.2.1,hU.2.2.2.1,
          LateGradient.finite (VolterraBridge.open_domain hK a) hE hU.1
            (D := D ∘ σ) (f := fun n => u (d (σ n))) (fun n => hz (σ n)) hC
            (fun n => hb (σ n)) ht,hU.2.2.2.2⟩⟩
  have hst := lemma9 hK
  obtain ⟨B,hB,hS⟩ := Mixed.exists_weightedEmbedding
  have restart : CriticalApply.Input K T := by
    intro a ha E' hE' h hh _ _ v hv _ f hf u hu
    exact RestartNorm.mild_of_linear hK hw hg (op.helmholtz hK) (op.dual hK)
      (op.project_test hK) hlin ha hE' hh hv hf hu
  have hpert := InitialPerturb.step hK hst htst hS hB
    (Mixed.testing_bound htst) hexist (CriticalApply.localRestart hK hw CriticalTime.control restart)
  exact theorem1_of_estimates hK hE (liftInvariant hK) (SteadyScaling.uniqueness hK nl.steady_unique)
    rest (linear_from_operators hstm hK hE op) (EnergyUnique.weakUniqueness_of_testing hK htst)
    hst hpert


namespace ClassicalData

variable {D : FixedDomain.Data}

theorem Basic.operators (H : Basic K D) : VolterraJoint.Operators K (D.evolution K) D.projection :=
  ⟨H.body,H.inputs.stokes H.body,H.inputs.helmholtz H.body,H.inputs.compose H.body,
    H.inputs.dual H.body,H.inputs.project_test H.body,H.inputs.stokes_low,
    H.inputs.interior H.body,H.inputs.low,H.inputs.duhamel H.body⟩

theorem Equations.data (H : Equations K D) : OperatorData K (D.evolution K) D.projection := by
  have hs := StokesTestLimit.pairing H.operators H.inputs H.tested
  obtain ⟨hv,hg⟩ := StokesGradientLimit.of_inputs H.body H.inputs hs
  exact ⟨H.inputs,hs,hv,hg⟩

theorem Equations.mild (H : Equations K D) : ReverseFlow.StokesMild K (D.evolution K) := by
  have hK := H.body
  have op := H.data
  have htst := testing hK
  have hden : ∀ a ∈ Ioc (0:ℝ) (1/4), DualMild.Density (exterior K a) :=
    fun _ ha => GraphApprox.velocity hK ha.1
  have hr := StokesConsequences.regular H.operators H.inputs H.tested H.transverse
  exact DualMild.stokesMild_of_regular hK htst (op.stokes hK) (op.helmholtz hK)
    (op.compose hK) (op.dual hK) (op.preliminary hK) (op.duhamel hK) op.initial (op.project_test hK)
    (VolterraBridge.gradient hK (op.interior hK) (op.helmholtz hK) (op.project_test hK))
    (op.interior hK).continuousSlices (op.spatial hK) hr hden

/-- On L² the supplied projection is forced to be the orthogonal
projection onto the solenoidal subspace. -/
theorem Equations.helmholtz (H : Equations K D) (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (f : Field) (hf : MemLp f 2 (dx (exterior K a))) :
    let Ω := exterior K a
    Datum Ω (D.projection a f) ∧ eLpNorm (D.projection a f) 2 (dx Ω) ≤ eLpNorm f 2 (dx Ω) ∧
      ∀ g, Datum Ω g → pairing Ω (D.projection a f) g = pairing Ω f g :=
  StokesIdentification.orthogonal H.operators H.mild ha hf

end ClassicalData

/-! The numbered statements use a single construction. No composition,
stress pairing or energy identity at nonzero drift is an input. -/


variable {S : FixedDomain.Semigroup} {Q : Field → Field}

theorem lemma2_borel (H : ClassicalData.Primary K S Q) : Window K ((ClassicalData.build K S Q).evolution K) :=
  window_from_operators H.body H.equations.inputs

/-- The same estimates for Lebesgue measurable drives via a Borel
representative. The extended maps agree with the original maps on
Borel drives, including every continuous start in Theorem 1. -/
theorem lemma2 (H : ClassicalData.Primary K S Q) :
    MeasurableWindow.Estimates K (MeasurableWindow.extended ((ClassicalData.build K S Q).evolution K)) :=
  MeasurableWindow.extend (lemma2_borel H)

theorem lemma3 (H : ClassicalData.Primary K S Q) :
    VanishingBody K ((ClassicalData.build K S Q).evolution K) :=
  vanishing_from_operators H.body H.equations.inputs H.equations.mild

theorem lemma5_of_vector (hE : Lift E) (H : ClassicalData.Primary K S Q) :
    FarEstimate K ((ClassicalData.build K S Q).evolution K) E :=
  far_from_operators H.body hE H.equations.data

theorem lemma6 (hE : Lift E) (H : ClassicalData.Primary K S Q) :
    CompactEstimate K ((ClassicalData.build K S Q).evolution K) E :=
  compact_from_operators H.equations.mild H.body hE H.equations.data

theorem proposition7 (hE : Lift E) (H : ClassicalData.Primary K S Q) :
    LinearEstimate K ((ClassicalData.build K S Q).evolution K) E :=
  linear_from_operators H.equations.mild H.body hE H.equations.data

/-- The three starting-problem conclusions for a body with the stated
zero-speed Stokes and projection data and the additional regularity and
stationary uniqueness hypotheses. The lift is constructed. -/
theorem theorem1 (H : ClassicalData.Initial K S Q)
    (h8 : ∀ a ∈ Ioc (0:ℝ) (1/4), StokesEight.Estimates K (ClassicalData.seed S Q) a)
    (huniq : SteadyScaling.Uniqueness K) : StartingProblem K := by
  obtain ⟨E,hE⟩ := Geometry.exists_lift
  have nl : NonlinearData K ((ClassicalData.build K S Q).evolution K) :=
    ⟨fun a ha => StokesEight.analytic H ha (h8 a ha),huniq⟩
  have hp := StokesDerivative.primary H (fun a ha => (h8 a ha).spatial)
  exact start_from_operators H.body hE hp.equations.data hp.equations.mild nl

end Finn
