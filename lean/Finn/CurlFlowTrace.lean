-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CurlFlowBounds
public import Finn.FreeLiftContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.CurlFlow
open Vorticity FarSource Finn.Representation

/-! The curl trace depends only on two compact, solenoidal spatial tests
of the exterior velocity. No time continuity of the stream is required. -/

def weakTrace (Ω : Set Plane) (I : Set ℝ) (v : Flow) : Prop :=
  ∀ φ : Field, SmoothTest Ω φ → (∀ y, divV φ y = 0) →
    ContinuousOn (fun s => pairing Ω (v s) φ) I

def curlContinuous (I : Set ℝ) (w : Flow) : Prop :=
  ∀ g, SmoothTest univ g → ContinuousOn (fun s => ∫ y, curlTerm (w s y) g y) I

/-- Test ζ curl u + mρ using m = -⟨curl u, ζ⟩. The derivative of ζ is
supported inside the annulus even though ζ is one near infinity. -/
def maskedPair (Ω : Set Plane) (ζ ρ : Scalar) (u : Field) (g : Scalar) : ℝ :=
  pairing Ω u (Geometry.streamVelocity (ζ * g)) -
    pairing Ω u (Geometry.streamVelocity ζ) * ∫ y, ρ y * g y

variable {I : Set ℝ} {Ω K : Set Plane} {ζ ρ g : Scalar} {h : Speed} {v B : Flow}
  {F : Stress} {ψ : ℝ → Scalar} {s : ℝ} {l p r S C : ℝ≥0∞}

theorem curl_integrable {u : Field} (hu : MemLp u l volume) (hl : 1 ≤ l)
    (hg : SmoothTest univ g) : Integrable (fun y => curlTerm (u y) g y) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hi := hu.of_le (measurable_U hu.aestronglyMeasurable i)
    (ae_of_all _ fun y => U_bound _ i)
  exact (hi.locallyIntegrable hl).integrable_smul_right_of_hasCompactSupport
    (smooth_Dx hg.1 i).continuous (hg.2.1.fderiv_apply ℝ (axis i))

private theorem rot_test (hz : Mask ζ) (ho : outside ⊆ Ω) :
    SmoothTest Ω (Geometry.streamVelocity ζ) :=
  ⟨Geometry.smooth_streamVelocity hz.smooth,
    compact_band.of_isClosed_subset (isClosed_tsupport _) hz.rot_support,
    fun _ hy => ho (band_subset (hz.rot_support hy)).1⟩

private theorem mul_test (hz : Mask ζ) (ho : outside ⊆ Ω) (hg : SmoothTest univ g) :
    SmoothTest Ω (Geometry.streamVelocity (ζ * g)) := by
  have ht := Geometry.smoothTest_streamVelocity (hz.mul_test hg)
  exact ⟨ht.1, ht.2.1, ht.2.2.trans ho⟩

private theorem pairing_eq (u : Field) (hs : tsupport (Geometry.streamVelocity g) ⊆ Ω) :
    pairing Ω u (Geometry.streamVelocity g) = ∫ y, curlTerm (u y) g y := by
  simp only [pairing, dx, curlTerm_eq]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : y ∉ tsupport (Geometry.streamVelocity g) := fun h => hy (hs h)
  rw [image_eq_zero_of_notMem_tsupport hn, inner_zero_right]

theorem maskedPair_continuous (hz : Mask ζ) (ho : outside ⊆ Ω)
    (ht : weakTrace Ω I v) (hg : SmoothTest univ g) (ρ : Scalar) :
    ContinuousOn (fun s => maskedPair Ω ζ ρ (v s) g) I :=
  (ht _ (mul_test hz ho hg) (Geometry.divV_streamVelocity (hz.mul_test hg).1)).sub
    ((ht _ (rot_test hz ho) (Geometry.divV_streamVelocity hz.smooth)).mul continuousOn_const)

/-- Explicit curl value at any slice where the cut and mass identities
hold. Each splitting of a spatial integral uses absolute integrability. -/
theorem curl_eq (hz : Mask ζ) (hr : UnitBump ρ) (ho : outside ⊆ Ω)
    (hu : MemLp (corrected ζ ρ v ψ s) l volume) (hl : 1 ≤ l)
    (ha : Integrable (q' ζ ρ v ψ s)) (hg : SmoothTest univ g)
    (hc : (∫ y, curlTerm (v s y) (ζ * g) y) =
      ∫ y, curlTerm (cutVelocity ζ v ψ s y) g y - cutError ζ v ψ s y * g y)
    (hm : m ζ v ψ s = -(∫ y, curlTerm (v s y) ζ y ∂dx annulus)) :
    (∫ y, curlTerm (corrected ζ ρ v ψ s y) g y) = maskedPair Ω ζ ρ (v s) g := by
  have hs : tsupport (q' ζ ρ v ψ s) ⊆ annulus :=
    (centered_support (hz.support_q (v s) (ψ s))).trans (union_subset band_subset hr.1.2.2)
  have hd := curl_difference (cutVelocity ζ v ψ s) hs ha hg
  let d := fun y => (curlTerm (cutVelocity ζ v ψ s y) g y - q' ζ ρ v ψ s y * g y) -
    curlTerm (corrected ζ ρ v ψ s y) g y
  have hdz : ZeroIntegral d := hd
  have hi := curl_integrable hu hl hg
  have hj : Integrable (fun y => m ζ v ψ s * (ρ y * g y)) :=
    ((hr.1.1.continuous.mul hg.1.continuous).integrable_of_hasCompactSupport
      hr.1.2.1.mul_right).const_mul _
  have he : (fun y => curlTerm (cutVelocity ζ v ψ s y) g y - cutError ζ v ψ s y * g y) =
      fun y => (curlTerm (corrected ζ ρ v ψ s y) g y + d y) - m ζ v ψ s * (ρ y * g y) := by
    funext y
    simp only [d, q', centered, cutError, m]
    ring
  have hmass : m ζ v ψ s = -pairing Ω (v s) (Geometry.streamVelocity ζ) := by
    rw [hm, pairing_eq _ (rot_test hz ho).2.2,
      ← pairing_eq (v s) (hz.rot_support.trans band_subset)]
    simp only [pairing, curlTerm_eq]
  rw [maskedPair, pairing_eq _ (mul_test hz ho hg).2.2, hc, he,
    integral_sub (hi.fun_add hdz.1) hj, integral_add hi hdz.1, hdz.2, integral_const_mul, hmass]
  ring

theorem curl_of_system (hs : FarSource.System I ζ ρ h v F ψ B p r C) (ho : outside ⊆ Ω)
    (hi : s ∈ I) (hu : MemLp (corrected ζ ρ v ψ s) l volume) (hl : 1 ≤ l)
    (hg : SmoothTest univ g) :
    (∫ y, curlTerm (corrected ζ ρ v ψ s y) g y) = maskedPair Ω ζ ρ (v s) g :=
  curl_eq hs.mask hs.bump ho hu hl (hs.velocity s hi).meanZero.1 hg
    (hs.curl s hi g hg) (hs.mass s hi)

theorem trace_of_system (hs : FarSource.System I ζ ρ h v F ψ B p r C)
    (ho : outside ⊆ Ω) (ht : weakTrace Ω I v)
    (hu : ∀ s ∈ I, MemLp (corrected ζ ρ v ψ s) l volume) (hl : 1 ≤ l) :
    curlContinuous I (corrected ζ ρ v ψ) := by
  intro g hg
  exact (maskedPair_continuous hs.mask ho ht hg ρ).congr
    (fun s hi => curl_of_system hs ho hi (hu s hi) hl hg)

/-- A trace for the unknown in Duhamel suffices. The extra pairing of
the fixed lift is continuous even for a singular Stieltjes drive. -/
theorem weakTrace_of_lifted {T : Evolution} {E : Field} {P : Trajectory}
    (hK : Body K) (hE : Lift E) (hp : P.Solution K T E)
    (ht : weakTrace (exterior K P.a) P.I (P.z E)) :
    weakTrace (exterior K P.a) P.I P.v := by
  intro φ hφ hd
  have hL : Continuous (fun s => (P.lam * P.h s) * Weak.dot E φ) :=
    (continuous_const.mul (FreeLift.continuous_speed hp.2.2.1)).mul continuous_const
  refine ((ht φ hφ hd).sub hL.continuousOn).congr ?_
  intro s hs
  simp only [Pi.sub_apply, Tested.final_pairing hK hE hp hs hφ, Tested.dot_smul_left,
    Tested.dot_indicator_left (Tested.measurable_exterior hK _), add_sub_cancel_right]

theorem linear_trace {T : Evolution} {E : Field} {P : Trajectory}
    (hr : LinearResult K T E P ζ ρ ψ B C) (hK : Body K) (hp : P.Solution K T E)
    (ht : weakTrace (exterior K P.a) P.I P.v) :
    curlContinuous P.I (corrected ζ ρ P.v ψ) :=
  trace_of_system hr.toSystem (outside_exterior hK hp.1) ht (fun _ => linear_four hr)
    (by norm_num)

/-- A slice version for endpoints, where the momentum equation and
the System data need not be available. -/
theorem curl_of_potential (hz : Mask ζ) (hr : UnitBump ρ) (ho : outside ⊆ Ω)
    (hΩ : MeasurableSet Ω) (hv : MemLp (v s) p (dx Ω)) (hp : 1 ≤ p)
    (hs : Potential r S (v s) (ψ s))
    (hu : MemLp (corrected ζ ρ v ψ s) l volume) (hl : 1 ≤ l)
    (hg : SmoothTest univ g) :
    (∫ y, curlTerm (corrected ζ ρ v ψ s y) g y) = maskedPair Ω ζ ρ (v s) g := by
  have he : Stream (extend Ω v s) (ψ s) := hs.stream ho hΩ hp hv
  refine curl_eq hz hr ho hu hl ?_ hg ?_ (mass_annulus hz ho he)
  · rw [q', ← extend_error hz ho]
    exact (centered_zero hr (q_integrable hz he)).1
  rw [← extend_curl hz ho hg, ← extend_cutVelocity hz ho, ← extend_error hz ho]
  exact cut_curl hz he hg

section Energy

variable {P : EnergyData}

theorem energy_weakTrace (hp : P.Valid K) :
    weakTrace (exterior K P.a) (Icc 0 P.T) P.z := by
  intro φ hφ _
  have hm : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  exact hp.2.2.2.2.2.2.2.2.1 φ (hm.restrict _)

/-- The weak continuity already present in Valid supplies the trace on
the full closed interval. At time zero the pairing uses the given datum. -/
theorem energy_trace (hr : EnergyResult K P ζ ρ ψ B S C)
    (hK : Body K) (hp : P.Valid K) (hS : S < ⊤)
    (hψ : ∀ s ∈ Icc 0 P.T, Potential 2 S (P.z s) (ψ s)) :
    curlContinuous (Icc 0 P.T) (corrected ζ ρ P.z ψ) ∧
    ∀ g, SmoothTest univ g →
      (∫ y, curlTerm (corrected ζ ρ P.z ψ 0 y) g y) =
        maskedPair (exterior K P.a) ζ ρ P.z₀ g := by
  have ho := outside_exterior hK hp.1
  have hu := (energy_closed hr hK hp hS hψ).1
  have he (s : ℝ) (hs : s ∈ Icc 0 P.T) {g : Scalar} (hg : SmoothTest univ g) :=
    curl_of_potential hr.mask hr.bump ho (Tested.measurable_exterior hK _)
      (energy_velocity hp hs) one_le_two (hψ s hs) (hu s hs).1 one_le_two hg
  constructor
  · intro g hg
    exact (maskedPair_continuous hr.mask ho (energy_weakTrace hp) hg ρ).congr
      (fun s hs => he s hs hg)
  intro g hg
  have h0 (φ : Field) : pairing (exterior K P.a) (P.z 0) φ =
      pairing (exterior K P.a) P.z₀ φ :=
    integral_congr_ae (hp.2.2.2.2.2.2.1.mono fun y hy => congrArg (inner ℝ · (φ y)) hy)
  rw [he 0 (left_mem_Icc.mpr hp.2.2.1.le) hg, maskedPair, maskedPair, h0, h0]

end Energy
end Finn.CurlFlow
