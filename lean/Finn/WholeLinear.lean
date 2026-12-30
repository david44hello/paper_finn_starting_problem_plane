-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CurlFlow
public import Finn.MildWeak
public import Finn.KernelExplicit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.WholeLinear

open Vorticity FarSource Finn.Representation

/-! Finite-interval propagation for the velocity recovered from its
vorticity. The data below live on the whole plane. The projection,
the shift, and all signs in the integral use the explicit kernels. -/

structure Data (I : Set ℝ) (h : Speed) (w : Flow) (c : Coefficients) : Prop where
  interval : I = univ ∨ ∃ s, I = Iio s
  speed : Continuous h ∧ ∀ t, h t ∈ Icc (0:ℝ) 1
  fields : JointResult I w c
  equation : ∀ f, ScalarTest I f → Vanishes (CurlFlow.balance h w c f)
  trace : CurlFlow.curlContinuous I w
  velocity : ∀ s ∈ I, MemLp (w s) 4 volume ∧ Solenoidal univ (w s)
  bounded : ∀ t, (⨆ s ∈ I ∩ Iic t, eLpNorm (w s) 4 volume) < ⊤
  coefficients : ∀ t ∈ I, ∃ M : ℝ≥0∞, M < ⊤ ∧
    (∀ᵐ s ∂volume.restrict (Iic t), ∀ i, Bound 3 (c.first i s) M) ∧
    (∀ s ≤ t, ∀ i j, Bound 3 (c.second i j s) M)
  force : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ᵐ s ∂volume.restrict I, eLpNorm (c.force s) 3 volume ≤ M

def shift (h : Speed) (t : ℝ) (y : Plane) (τ : ℝ) (z : Plane) :=
  y - z - (distance h t τ,0)

def propagated (h : Speed) (w : Flow) (t r : ℝ) (y : Plane) :=
  Extension.heat (w (t-r)) r (y - (distance h t r, 0))

def Formula (h : Speed) (w : Flow) (c : Coefficients) (t r : ℝ) (y : Plane) : Prop :=
  ∃ (a : Fin 2 → Vec) (b : Fin 2 → Fin 2 → Vec) (d : Vec),
    (∀ i, Integrates (Ioo 0 r) univ (fun τ z =>
      c.first i (t-τ) z • Oseen.first i τ (shift h t y τ z)) (a i)) ∧
    (∀ i j, Integrates (Ioo 0 r) univ (fun τ z =>
      c.second i j (t-τ) z • Oseen.second i j τ (shift h t y τ z)) (b i j)) ∧
    Integrates (Ioo 0 r) univ (fun τ z =>
      Oseen.divergence τ (shift h t y τ z) (c.force (t-τ) z)) d ∧
    w t y - propagated h w t r y = (∑ i, a i) + (∑ i, ∑ j, b i j) + d

def Law : Prop :=
  ∀ I h w c, Data I h w c → ∀ t ∈ I, ∀ r : ℝ, 0 < r → ∀ᵐ y, Formula h w c t r y

variable {K : Set Plane} {P : Trajectory} {T : Evolution} {E : Field}
  {ζ ρ : Scalar} {ψ : ℝ → Scalar} {B : Flow} {S : ℝ≥0∞}
  {L : PlaneStreams 4 6} {b : Bogovskii 3}

theorem force_estimate (hK : Body K) (hp : P.Solution K T E) (hz : Mask ζ)
    (hj : Joint P.I (cutForce ζ P.F)) :
    ∀ᵐ s ∂volume.restrict P.I, eLpNorm (cutForce ζ P.F s) 3 volume ≤ 4 * P.Z K := by
  let Ω := exterior K P.a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have ho := outside_exterior hK hp.1
  have hΩ := Tested.measurable_exterior hK P.a
  filter_upwards [ae_restrict_mem (time_measurable hp.2.2.1), hj.prodMk_left,
    hp.2.2.2.2.1.prodMk_left] with s hs hm hF
  have hi : eLpNorm (Ω.indicator (P.F s)) 3 volume = eLpNorm (P.F s) 3 (dx Ω) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet
  refine le_trans (eLpNorm_mono hm (g := Ω.indicator (P.F s)) ?_) ?_
  · intro y
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy,cutForce,norm_smul,Real.norm_of_nonneg (hz.range y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz.range y).2
    · simp [cutForce, zero_off hz ho hy]
  rw [hi]
  exact (eLpNorm_mono_real hF (fun y => Extension.norm_le_matrixSize (P.F s y))).trans
    ((Smoothing.tensorNorm_three _ _).trans (mul_le_mul_right (stress_le K hs) _))

theorem data (hK : Body K) (hp : P.Solution K T E) (hS : S < ⊤)
    (ha : ∀ t, P.annulus t < ⊤) (ht : CurlFlow.weakTrace (exterior K P.a) P.I P.v)
    (hr : LinearResult K T E P ζ ρ ψ B S)
    (hj : JointResult P.I (cutVelocity ζ P.v ψ) (coefficients ζ ρ P.h P.v P.F ψ B)) :
    Data P.I P.h (CurlFlow.corrected ζ ρ P.v ψ) (coefficients ζ ρ P.h P.v P.F ψ B) := by
  obtain ⟨_,hv,hb,hc⟩ := CurlFlow.linear hr hK hp hS ha ht
  have hZ := hp.2.2.2.2.2.2.2.1
  exact ⟨hp.2.2.1.1,⟨FreeLift.continuous_speed hp.2.2.1,Weak.drive_bounds hp.2.2.1⟩,
    CurlFlow.joint hj,fun _ hf => CurlFlow.linear_product hr hK hp hS ha (CurlFlow.joint hj) hf,
    hc,hv,hb,fun t hi =>
      ⟨S * (P.annulus t + P.Z K),ENNReal.mul_lt_top hS (ENNReal.add_lt_top.mpr ⟨ha t,hZ⟩),
        (ae_restrict_iff' measurableSet_Iic).mpr (hr.pastBounds t hi).first,
        fun s hs i j => (((hr.pastBounds t hi).velocity s hs).second i j).weaken
          (mul_le_mul_right le_self_add _)⟩,
    ⟨4 * P.Z K,by finiteness,force_estimate hK hp hr.mask hj.force⟩⟩

theorem restrict_integrates {I : Set ℝ} {g : ℝ → Field} {d : Vec} {Ω : Set Plane}
    (hd : Integrates I univ g d) (hz : ∀ r, ∀ y ∉ Ω, g r y = 0) : Integrates I Ω g d := by
  have hi (r : ℝ) : (∫ z, g r z ∂dx Ω) = ∫ z, g r z ∂dx univ := by
    rw [dx,dx,Measure.restrict_univ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz r)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hd.spatial] with r hr
    rw [dx,Measure.restrict_univ] at hr
    exact hr.restrict
  · simp_rw [hi]; exact hd.temporal
  · simp_rw [hi]; exact hd.value

def Trace (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ P : Trajectory, P.Solution K T E → CurlFlow.weakTrace (exterior K P.a) P.I P.v

theorem finiteLaw (hK : Body K) (hE : Lift E) (ht : Trace K T E) (hw : Law)
    (hl : L.Families) (hb : b.Families) : FarBridge.FiniteLaw K T E L b Oseen.J := by
  intro ζ ρ S hS P hp ha ψ B hr t hi r hr'
  have hj := hr.joint_fields hK hE hp ha hl hb
  have hD := data hK hp hS ha (ht P hp) hr hj
  filter_upwards [ae_restrict_of_ae (hw _ _ _ _ hD t hi r hr'),ae_restrict_mem Biot.far_meas]
    with y hy hyf
  obtain ⟨a,c,d,ha',hc,hd,he⟩ := hy
  refine ⟨a,c,d,ha',hc,restrict_integrates hd ?_,?_⟩
  · intro τ z hz
    simp [coefficients,cutForce,zero_off hr.mask (outside_exterior hK hp.1) hz]
  · change cutVelocity ζ P.v ψ t y - biot (q' ζ ρ P.v ψ t) y -
      earlierHeat P ζ ρ ψ t r y = _ at he
    rw [hr.far t hi y hyf] at he
    change P.v t y - earlierHeat P ζ ρ ψ t r y =
      biot (q' ζ ρ P.v ψ t) y + _ + _ + _
    rw [add_assoc (biot _ _), add_assoc (biot _ _), ← he]
    abel

end Finn.WholeLinear
