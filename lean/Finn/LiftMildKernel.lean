-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildGraph
public import Finn.LiftMildCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

open EnergyTest MildWeak

/-! Single homogeneous trajectories, extended by zero through their
initial time. The initial datum is projected, so testing against a
solenoidal field gives the pairing with e itself. The exceptional set
for the Sobolev trace can depend on the initial time. -/

variable {K Ω : Set Plane} {T : Evolution} {h : Speed} {e g : Field}
  {U : ℝ → Flow} {D : ℝ → Stress} {s t k a : ℝ} {μ : Measure ℝ}

def row (U : ℝ → Flow) (r : ℝ) := Function.uncurry (U r)
def column (D : ℝ → Stress) (i : Fin 2) (r : ℝ) : Flow := fun t y => D r t y i

structure Orbit (Ω : Set Plane) (h : Speed) (e : Field)
    (U : ℝ → Flow) (D : ℝ → Stress) : Prop where
  joint : Measurable (Function.uncurry (row U))
  grad : ∀ i, Measurable (Function.uncurry (row (column D i)))
  causal : ∀ r t, t ≤ r → U r t = 0
  sol : ∀ r t, Solenoidal Ω (U r t)
  bound : ∀ r t, eLpNorm (U r t) 2 (dx Ω) ≤ eLpNorm e 2 (dx Ω)
  dissip : ∀ i r k, 0 < k → mass (cylinder Ω k) (row (column D i) r) ≤ mass (dx Ω) e
  trace : ∀ r, ∀ᵐ t, ZeroTrace Ω (U r t) (D r t)
  weak : ∀ r g, MemLp g 2 (dx Ω) → ContinuousOn (fun t => pairing Ω (U r t) g) (Ioi r)

structure Kernel (Ω : Set Plane) (h : Speed) (e : Field)
    (U : ℝ → Flow) (D : ℝ → Stress) : Prop extends Orbit Ω h e U D where
  initial : ∀ r ≥ 0, ∀ k > 0, ∀ φ, Test Ω (Ioo 0 k) φ →
    (∫ p, inner ℝ (row U r p) (Function.uncurry (adj h φ) p) ∂cylinder Ω k) =
      -pairing Ω e (φ r)

/-- Existence of the homogeneous response to a single L² datum, with
jointly measurable representatives in the initial and observation times. -/
def Impulses (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Continuous h → MeasurableSpeed h → ∀ e, MemLp e 2 (dx (exterior K a)) →
    ∃ U D, Kernel (exterior K a) h e U D

/-- The same law for the specified projected evolution. Only individual
positive-time values need agree almost everywhere in space. -/
def Projected (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Continuous h → MeasurableSpeed h → ∀ e, MemLp e 2 (dx (exterior K a)) →
    ∃ U D, Kernel (exterior K a) h e U D ∧
      ∀ r ≥ 0, ∀ t > r, U r t =ᵐ[dx (exterior K a)] T.projected a h t r e

theorem Projected.impulses (hp : Projected K T) : Impulses K := by
  intro a ha h hc hh e he
  obtain ⟨U,D,hU,_⟩ := hp a ha h hc hh e he
  exact ⟨U,D,hU⟩

def response (μ : Measure ℝ) (U : ℝ → Flow) : Flow := fun t => avg μ (fun r => U r t)
def derivative (μ : Measure ℝ) (D : ℝ → Stress) : Stress :=
  fun t => meanGrad μ (fun r => D r t)

theorem slice_meas (hm : Measurable (Function.uncurry (row U))) (t : ℝ) :
    Measurable (Function.uncurry fun r => U r t) :=
  hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

namespace Orbit

variable (hu : Orbit Ω h e U D) (he : MemLp e 2 (dx Ω))

include hu in
theorem mem (r t : ℝ) (he : MemLp e 2 (dx Ω)) : MemLp (U r t) 2 (dx Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((hu.bound r t).trans_lt he.eLpNorm_lt_top)

include hu he in
theorem kinetic_bound (r t : ℝ) : mass (dx Ω) (U r t) ≤ mass (dx Ω) e := by
  rw [← sq_norm (hu.mem r t he).aestronglyMeasurable, ← sq_norm he.aestronglyMeasurable]
  exact pow_le_pow_left₀ bot_le (hu.bound r t) _

include hu he in
theorem cylinder_mass (r k : ℝ) :
    mass (cylinder Ω k) (row U r) ≤ mass (dx Ω) e * ENNReal.ofReal k := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  simpa only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] using!
    mass_prod_le (μ := volume.restrict (Ioo 0 k)) (f := U r)
      hu.joint.of_uncurry_left (hu.kinetic_bound he r)

end Orbit

namespace Kernel

variable (hu : Kernel Ω h e U D) (he : MemLp e 2 (dx Ω)) (hμ : μ univ ≤ 1)

include hu he hμ in
theorem slice_bound (t : ℝ) :
    mass (μ.prod (dx Ω)) (Function.uncurry fun r => U r t) ≤ mass (dx Ω) e := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (mass_prod_le (slice_meas hu.joint t) (fun r => hu.kinetic_bound he r t)).trans
    (mul_le_of_le_one_right' hμ)

include hu he hμ in
theorem slice_fin (t : ℝ) :
    mass (μ.prod (dx Ω)) (Function.uncurry fun r => U r t) < ⊤ :=
  (hu.slice_bound he hμ t).trans_lt (mass_fin he)

variable [IsFiniteMeasure μ]

include hu he hμ in
theorem response_mem (t : ℝ) : MemLp (response μ U t) 2 (dx Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact avg_mem hμ (slice_meas hu.joint t) (hu.slice_fin he hμ t)

include hu he hμ in
theorem response_bound (t : ℝ) :
    eLpNorm (response μ U t) 2 (dx Ω) ≤ eLpNorm e 2 (dx Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.rpow_two, ENNReal.rpow_two]
  rw [sq_norm (hu.response_mem he hμ t).aestronglyMeasurable, sq_norm he.aestronglyMeasurable]
  exact (avg_mass hμ (slice_meas hu.joint t)).trans (hu.slice_bound he hμ t)

omit [IsFiniteMeasure μ] in
include hu hμ in
theorem grad_bound (hk : 0 < k) (i : Fin 2) :
    mass (μ.prod (cylinder Ω k)) (Function.uncurry (row (column D i))) ≤ mass (dx Ω) e := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (mass_prod_le (hu.grad i) (fun r => hu.dissip i r k hk)).trans
    (mul_le_of_le_one_right' hμ)

include hu he hμ in
theorem grad_slice (hk : 0 < k) (i : Fin 2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 k),
      mass (μ.prod (dx Ω)) (Function.uncurry fun r => column D i r t) < ⊤ := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let ν := volume.restrict (Ioo 0 k)
  let f := fun r t => mass (dx Ω) (column D i r t)
  have hf : Measurable (Function.uncurry f) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × Plane => column D i p.1.1 p.1.2 p.2) :=
      (hu.grad i).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact (hm.eNorm.pow_const (2 : ℕ)).lintegral_prod_right'
  have hb : (∫⁻ r, ∫⁻ t, f r t ∂ν ∂μ) < ⊤ := by
    have hh := (hu.grad_bound hμ hk i).trans_lt (mass_fin he)
    rw [mass_prod (hu.grad i)] at hh
    refine lt_of_eq_of_lt (lintegral_congr fun r => ?_) hh
    exact (mass_prod (f := column D i r) (hu.grad i).of_uncurry_left).symm
  rw [lintegral_lintegral_swap hf.aemeasurable] at hb
  filter_upwards [ae_lt_top hf.lintegral_prod_left hb.ne] with t ht
  rw [mass_prod (slice_meas (hu.grad i) t)]
  exact ht

include hu he hμ in
theorem energy (hk : 0 < k) : EnergyClass Ω (response μ U) k := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  refine ⟨(avg_meas (μ := μ) hu.joint).aestronglyMeasurable,
    lt_of_le_of_lt (iSup₂_le fun t _ => hu.response_bound he hμ t) he.eLpNorm_lt_top,
    derivative μ D, memLp_pi_iff.mpr (fun i =>
      avg_mem hμ (hu.grad i) ((hu.grad_bound hμ hk i).trans_lt (mass_fin he))), ?_⟩
  have hm : MeasurableSet {p : ℝ × ℝ | ZeroTrace Ω (U p.1 p.2) (D p.1 p.2)} := by
    apply measurable_trace Ω (u := Function.uncurry U) (G := Function.uncurry D)
    · exact hu.joint.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    · exact measurable_pi_iff.mpr fun i => (hu.grad i).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 k), ∀ᵐ r ∂μ, ZeroTrace Ω (U r t) (D r t) :=
    (Measure.ae_ae_comm (p := fun r t => ZeroTrace Ω (U r t) (D r t)) hm).mp
      (ae_of_all _ fun r => ae_restrict_of_ae (hu.trace r))
  filter_upwards [hs, ae_all_iff.mpr (hu.grad_slice he hμ hk)] with t ht hd
  exact avg_trace (D := fun r => D r t) hμ (slice_meas hu.joint t) (hu.slice_fin he hμ t)
    (fun i => slice_meas (hu.grad i) t) hd ht

end Kernel
end Finn.LiftMild
