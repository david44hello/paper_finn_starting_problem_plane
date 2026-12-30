-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.WindowInputs
public import Finn.VolterraJointContinuity
public import Finn.DuhamelForwardStokes
public import Finn.DuhamelTrace
public import Finn.GraphVelocity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.StokesGradientLimit

open AnnulusBuild (zero_speed)
open DualMild (Probe)
open Window (component loss)

/-! Strong initial traces of the zero-speed flow. Self-adjointness moves
the time equation to a solenoidal probe, leaving the Laplacian on the
initial datum. Solenoidal density then permits arbitrary spatial tests.
The diagonal Stokes bounds give integrable majorants for the velocity
and each derivative separately. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a t : ℝ} {f g q : Field}

/-- Only the weak velocity equation and trace on smooth solenoidal
initial data are used. -/
def ProbeLaw (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ q, Probe (exterior K a) q →
    let Ω := exterior K a
    let V := fun r => T.forward a 0 r 0 q
    MildWeak.Equation Ω 0 0 V ∧ MildWeak.Trace Ω 0 V (pairing Ω q)

private theorem datum (hq : Probe Ω q) : Datum Ω q :=
  Geometry.datum_of_smoothTest hq.1 hq.2

private theorem lap_datum (hg : Probe Ω g) : Datum Ω (lap g) :=
  Geometry.datum_of_smoothTest (AnnulusBuild.test_lap hg.1)
    (DuhamelForward.div_lap hg.1 hg.2)

private theorem good (hf : Datum Ω f) : VolterraSpace.Good Ω 2 f := by
  simpa only [VolterraSpace.Good, Datum, ENNReal.ofReal_ofNat] using hf

theorem probeLaw (hs : DuhamelForward.StokesLaws K T) : ProbeLaw K T :=
  fun a ha q hq => hs.velocity a ha q (DuhamelForward.test_mem hq.1 _) (datum hq).2

private theorem swap (A : VolterraJoint.Operators K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < t)
    (hf : Datum (exterior K a) f) (hq : Probe (exterior K a) q) :
    pairing (exterior K a) (T.forward a 0 t 0 f) q =
      pairing (exterior K a) (T.forward a 0 t 0 q) f := by
  have h := DualMild.initial_pair A.window A.dual A.project ha zero_speed ht hq hf
  rw [DualMild.orbit, sub_sub_cancel] at h
  have he := VolterraRestart.zero_agree A.body A.stokes A.helmholtz A.low A.interior A.rep
    ha ht one_lt_two le_rfl (good (datum hq)) false 0
  rw [h, DualMild.pairing_comm]
  exact VolterraBridge.congr_left he f

private theorem primitive (A : VolterraJoint.Operators K T P) (hs : ProbeLaw K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hg : Probe (exterior K a) g)
    (hq : Probe (exterior K a) q) :
    DuhamelForward.Primitive 0 (pairing (exterior K a) g q)
      (fun r => pairing (exterior K a) (T.forward a 0 r 0 g) q)
      (fun r => pairing (exterior K a) (T.forward a 0 r 0 (lap g)) q) := by
  obtain ⟨he,h₀⟩ := hs a ha q hq
  have H := DuhamelForward.primitive_of_stokes he h₀ hg.1 hg.2
  have hy (b : ℝ) :
      (fun r => pairing (exterior K a) (T.forward a 0 r 0 (lap g)) q) =ᵐ[volume.restrict (Ioo 0 b)]
      (fun r => pairing (exterior K a) (T.forward a 0 r 0 q) (lap g)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact swap A ha hr.1 (lap_datum hg) hq
  refine ⟨fun b hb => (H.integrable b hb).congr (hy b).symm, fun b hb => ?_⟩
  rw [swap A ha hb (datum hg) hq, DualMild.pairing_comm _ g q, integral_congr_ae (hy b)]
  exact H.eqn b hb

/-- Integral of the diagonal kernel in (ds). The flag selects a
derivative when true and the velocity when false. -/
def rate (j : Bool) (t : ℝ) : ℝ := if j then 2 * Real.sqrt t else t

private theorem kernel (ht : 0 < t) (j : Bool) :
    ∫⁻ r in Ioo 0 t, ENNReal.ofReal (r ^ (-loss j)) = ENNReal.ofReal (rate j t) := by
  rw [Window.lintegral_power ht (by cases j <;> norm_num [loss])]
  cases j
  · simp [rate, loss]
  · simp only [loss, rate, ↓reduceIte, Real.sqrt_eq_rpow]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    congr 1
    ring

private theorem diagonal (hS : Window.Stokes K T) (j : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ f, Datum (exterior K a) f →
      ∀ i : Fin 2, ∀ t > 0, ∀ q, MemLp q 2 (dx (exterior K a)) →
      (∫⁻ r in Ioo 0 t, ‖pairing (exterior K a) (component j i (T.forward a 0 r 0 f)) q‖ₑ) ≤
        ENNReal.ofReal (C * rate j t) * eLpNorm f 2 (dx (exterior K a)) *
          eLpNorm q 2 (dx (exterior K a)) := by
  obtain ⟨C,hC,h⟩ := VolterraSpace.stokes_bound hS one_lt_two le_rfl j
  refine ⟨C,hC,?_⟩
  intro a ha f hf i t ht q hq
  rw [ENNReal.ofReal_mul hC.le, mul_comm (ENNReal.ofReal C), ← kernel ht,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _ hf.1.eLpNorm_ne_top,
    ← lintegral_mul_const' _ _ hq.eLpNorm_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hb := h a ha i r hr.1 f (good hf)
  rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_mul hC.le, mul_comm (ENNReal.ofReal C)] at hb
  exact (RestartNorm.pairing_le (p := 2) (q := 2) _ _ _).trans (mul_le_mul_left hb _)

/-- The velocity increment is the integral of the orbit starting at
the Laplacian, tested against any L² field. In particular the test
need not be solenoidal. -/
theorem increment (A : VolterraJoint.Operators K T P) (hs : ProbeLaw K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hg : Probe (exterior K a) g) (ht : 0 < t)
    (hq : MemLp q 2 (dx (exterior K a))) :
    let Ω := exterior K a
    let Y := fun r => T.forward a 0 r 0 (lap g)
    IntegrableOn (fun r => pairing Ω (Y r) q) (Ioo 0 t) ∧
      pairing Ω (T.forward a 0 t 0 g) q = pairing Ω g q + ∫ r in Ioo 0 t, pairing Ω (Y r) q := by
  obtain ⟨C,_,hb⟩ := diagonal A.stokes false
  have hl := lap_datum hg
  have hm := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C * rate false t))
    hl.1.eLpNorm_lt_top
  have hx := DualMild.forward_datum A.window A.compose ha zero_speed ht (datum hg)
  have H := DualMild.extend (μ := volume.restrict (Ioo 0 t))
    (Y := fun r => T.forward a 0 r 0 (lap g)) (GraphApprox.velocity A.body ha.1)
    hm hx (datum hg) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact DualMild.forward_datum A.window A.compose ha zero_speed hr.1 hl) (by
      intro w hw
      have h := primitive A hs ha hg hw
      exact ⟨h.integrable t ht, hb a ha _ hl 0 t ht w (datum hw).1, h.eqn t ht⟩) hq
  exact ⟨H.1,H.2.2⟩

private theorem component_mem (hS : Window.Stokes K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hg : Probe (exterior K a) g) (ht : 0 < t)
    (j : Bool) (i : Fin 2) :
    MemLp (component j i (T.forward a 0 t 0 g)) 2 (dx (exterior K a)) ∧
      MemLp (component j i g) 2 (dx (exterior K a)) := by
  constructor
  · simpa only [ENNReal.ofReal_ofNat] using VolterraSpace.component_mem hS
      one_lt_two le_rfl ha (good (datum hg)) ht j i
  · cases j
    · exact (datum hg).1
    · exact DuhamelForward.test_mem (Tested.smooth_Dx hg.1 i) _

/-- Integration by parts inside the fluid transfers a derivative to
the Laplacian orbit. The resulting scalar integral is absolutely convergent. -/
theorem component_increment (A : VolterraJoint.Operators K T P) (hs : ProbeLaw K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hg : Probe (exterior K a) g) (ht : 0 < t)
    (j : Bool) (i : Fin 2) (hq : SmoothTest (exterior K a) q) :
    let Ω := exterior K a
    let Y := fun r => component j i (T.forward a 0 r 0 (lap g))
    IntegrableOn (fun r => pairing Ω (Y r) q) (Ioo 0 t) ∧
      pairing Ω (component j i (T.forward a 0 t 0 g) - component j i g) q =
        ∫ r in Ioo 0 t, pairing Ω (Y r) q := by
  intro Ω Y
  obtain ⟨hm,hn⟩ := component_mem A.stokes ha hg ht j i
  rw [VolterraJoint.pairing_sub hm hn (DuhamelForward.test_mem hq _)]
  cases j
  · obtain ⟨hi,he⟩ := increment A hs ha hg ht (DuhamelForward.test_mem hq _)
    exact ⟨hi,sub_eq_iff_eq_add'.mpr he⟩
  · obtain ⟨hi,he⟩ := increment A hs ha hg ht
      (DuhamelForward.test_mem (Tested.smooth_Dx hq i) _)
    have ho := VolterraBridge.open_domain A.body a
    have hY : (fun r => pairing Ω (Y r) q) =ᵐ[volume.restrict (Ioo 0 t)]
        (fun r => -pairing Ω (T.forward a 0 r 0 (lap g)) (Dx i q)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact VolterraBridge.parts ho
        (A.interior.free ha hr.1 one_lt_two le_rfl (good (lap_datum hg))) hq i
    refine ⟨hi.neg.congr hY.symm,?_⟩
    simp only [component, ↓reduceIte]
    rw [VolterraBridge.parts ho (A.interior.free ha ht one_lt_two le_rfl (good (datum hg))) hq,
      VolterraBridge.parts ho (hg.1.1.of_le (by simp)).contDiffOn hq,
      integral_congr_ae hY, integral_neg, he]
    ring

/-- Uniform quantitative bounds for all positive times and all admissible
body scales. The only norm of the datum on the right is that of its Laplacian. -/
theorem estimate (A : VolterraJoint.Operators K T P) (hs : ProbeLaw K T) (j : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ g, Probe (exterior K a) g →
      ∀ i : Fin 2, ∀ t > 0,
      eLpNorm (component j i (T.forward a 0 t 0 g) - component j i g) 2 (dx (exterior K a)) ≤
        ENNReal.ofReal (C * rate j t) * eLpNorm (lap g) 2 (dx (exterior K a)) := by
  obtain ⟨C,hC,hb⟩ := diagonal A.stokes j
  refine ⟨C,hC,?_⟩
  intro a ha g hg i t ht
  obtain ⟨hm,hn⟩ := component_mem A.stokes ha hg ht j i
  apply RestartNorm.norm_le_of_smooth (p := 2) (VolterraBridge.open_domain A.body a)
    (hm.sub hn) le_rfl
  intro q hq
  rw [(component_increment A hs ha hg ht j i hq).2]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (hb a ha _ (lap_datum hg) i t ht q (DuhamelForward.test_mem hq _))

private theorem rate_zero (j : Bool) : Tendsto (rate j) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  cases j
  · exact h
  · simpa using! h.sqrt.const_mul (2:ℝ)

private theorem component_trace (A : VolterraJoint.Operators K T P) (hs : ProbeLaw K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hg : Probe (exterior K a) g) (j : Bool) (i : Fin 2) :
    Tendsto (fun t => eLpNorm (component j i (T.forward a 0 t 0 g) - component j i g)
      2 (dx (exterior K a))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := estimate A hs j
  have hl := ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_ofReal ((rate_zero j).const_mul C))
    (Or.inr (lap_datum hg).1.eLpNorm_ne_top)
  rw [mul_zero, ENNReal.ofReal_zero, zero_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using hb a ha g hg i t ht

/-- Both strong traces follow from the weak velocity law on probes. -/
theorem traces (A : VolterraJoint.Operators K T P) (hs : ProbeLaw K T) :
    DuhamelTrace.StokesVelocity K T ∧ DuhamelTrace.StokesGradient K T :=
  ⟨fun _ ha _ hg hd => component_trace A hs ha ⟨hg,hd⟩ false 0,
    fun _ ha _ hg hd => component_trace A hs ha ⟨hg,hd⟩ true⟩

/-- Construct the traces directly from the window hypotheses, before
any operator data involving the strong traces have been assembled. -/
theorem of_inputs (hK : Body K) (op : WindowInputs K T P) (hs : DuhamelForward.StokesLaws K T) :
    DuhamelTrace.StokesVelocity K T ∧ DuhamelTrace.StokesGradient K T := by
  have hf := VolterraTop.formulas hK (op.stokes hK) (op.helmholtz hK) op.stokes_low
    (op.interior hK) op.low (op.stokes_high hK) op.high
  exact traces (P := P) ⟨hK,op.stokes hK,op.helmholtz hK,op.compose hK,op.dual hK,
    op.project_test hK,op.stokes_low,op.interior hK,op.low,hf⟩ (probeLaw hs)

/-- Velocity trace in the operator interface. -/
theorem velocity (A : VolterraJoint.Operators K T P) (op : WindowInputs K T P)
    (hs : DuhamelForward.StokesLaws K T) : DuhamelTrace.StokesVelocity K T :=
  (of_inputs A.body op hs).1

/-- Gradient trace in the operator interface. -/
theorem gradient (A : VolterraJoint.Operators K T P) (op : WindowInputs K T P)
    (hs : DuhamelForward.StokesLaws K T) : DuhamelTrace.StokesGradient K T :=
  (of_inputs A.body op hs).2

end Finn.StokesGradientLimit
