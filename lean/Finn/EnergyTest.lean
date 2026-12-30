-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestHeat
public import Finn.EnergyTestTrace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

open Capacity

variable {Ω K : Set Plane} {r a s t : ℝ} {u v : Flow} {P : Cut}
  {T : Evolution} {h : Speed} {g : Field}

/-- All smooth divergence-free fields which vanish near the obstacle
and have the indicated regularity are admissible. -/
theorem Regularity.admissible (hu : Regularity Ω r u)
    (hs : ∀ s ∈ Icc 0 r, ContDiff ℝ ∞ (u s))
    (hsupp : ∀ s ∈ Icc 0 r, tsupport (u s) ⊆ Ω)
    (hd : ∀ s ∈ Icc 0 r, ∀ y, divV (u s) y = 0) :
    Admissible Ω r u (fun s => Finn.grad (u s)) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  refine ⟨hu.meas, hu.bounded, hu.grad, ?_,
    fun s hx => smooth_solenoidal (hs s hx) (hsupp s hx) (hd s hx), hu.weak⟩
  have hi := (memLp_two_iff_integrable_sq_norm hu.grad.aestronglyMeasurable).mp hu.grad
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hi.prod_right_ae] with s hx hi'
  have h := Ioo_subset_Icc_self hx
  have hc : Continuous (Finn.grad (u s)) :=
    continuous_pi fun _ => ((hs s h).continuous_fderiv (by simp)).clm_apply continuous_const
  exact smooth_zeroTrace (hs s h) (hsupp s h) (hu.mem h)
    ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hi')

theorem Regularity.sub (hu : Regularity Ω r u) (hv : Regularity Ω r v)
    (hs : ∀ s ∈ Icc 0 r, ContDiff ℝ ∞ (u s))
    (ht : ∀ s ∈ Icc 0 r, ContDiff ℝ ∞ (v s)) : Regularity Ω r (u - v) := by
  refine ⟨hu.meas.sub hv.meas,
    lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hu.bounded, hv.bounded⟩), ?_, ?_⟩
  · exact iSup₂_le fun s h => (eLpNorm_sub_le (by norm_num)).trans
      (add_le_add (le_biSup (fun s => eLpNorm (u s) 2 (dx Ω)) h)
        (le_biSup (fun s => eLpNorm (v s) 2 (dx Ω)) h))
  · apply (hu.grad.sub hv.grad).ae_eq
    filter_upwards [lift_ae (Ω := Ω) (r := r) (ae_restrict_mem measurableSet_Ioo)] with p hp
    have h := Ioo_subset_Icc_self hp
    funext i
    change _ = Finn.grad (u p.1 - v p.1) p.2 i
    rw [Finn.grad, Dx, fderiv_sub ((hs _ h).differentiable (by simp) _)
      ((ht _ h).differentiable (by simp) _)]
    rfl
  · intro f hf
    refine ((hu.weak f hf).sub (hv.weak f hf)).congr fun s h => ?_
    simp only [pairing, Pi.sub_apply, inner_sub_left]
    rw [integral_sub (inner_integrable (hu.mem h) hf) (inner_integrable (hv.mem h) hf)]

theorem trial_admissible (hK : Body K) (ha : 0 < a) (hP : P.Valid a r u)
    (hu : Regularity (exterior K a) r u) (he : Regularity (exterior K a) r (P.error u)) :
    Admissible (exterior K a) r P.phi (fun s => grad (P.phi s)) := by
  have hsm (s : ℝ) (hs : s ∈ Icc 0 r) : ContDiff ℝ ∞ (u s) := by
    rw [← hP.represents s hs]
    exact Geometry.smooth_streamVelocity (hP.spatial s hs)
  have hp := hu.sub he hsm (fun _ hs => hP.smooth_error hs)
  rw [← P.phi_eq u] at hp
  refine hp.admissible (fun _ hs => hP.smooth_phi hs) ?_ (fun _ hs => hP.solenoidal hs)
  intro s _
  have ho : IsOpen (disk a) := isOpen_lt (by unfold radius; fun_prop) continuous_const
  have hh : tsupport (P.phi s) ⊆ (disk a)ᶜ :=
    closure_minimal (fun y hy h => hy (hP.zero_disk s y h)) ho.isClosed_compl
  exact hh.trans ((compl_subset_compl.mpr (body_subset_disk hK ha)).trans (compl_compl _).le)

/-- The homogeneous equation for the translated Gaussian tested inside
the fluid. No estimates or boundary condition on the free flow are assumed. -/
def FreeEquation (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ g : Field,
    SmoothTest (exterior K a) g → (∀ y, divV g y = 0) → ∀ r : ℝ, 0 < r →
    let u := fun s => freeAdjoint h t s g
    Momentum (exterior K a) (Ioo 0 r) (reversed h t) u 0

/-- The Gaussian solves the actual weak equation with the reversed
measurable speed. No boundary condition on this solution is imposed. -/
theorem freeEquation (K : Set Plane) : FreeEquation K := by
  intro a ha h hh t g hg _ r hr
  refine momentum_of_deriv hr (reversed_measurable hh t) (reversed_bound hh t)
    (fun s hs => free_smooth hg h t hs.1) (free_lip hh hg t r)
    (free_derivative hh hg t hr) (free_mem hh t r hg.1.continuous hg.2.1 _) ?_ ?_
  · exact fun i => (free_regular hh t r hg).grad.eval i
  · intro i
    apply ((free_regular hh t r (smooth_dx hg i)).grad.eval i).ae_eq
    filter_upwards [lift_ae (r := r) (Ω := exterior K a) (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    change Dx i (freeAdjoint h t p.1 (Dx i g)) p.2 = Dx i (Dx i (freeAdjoint h t p.1 g)) p.2
    rw [free_dx hg h t hp.1.le i]

/-- Every valid stream cutoff of finite cost is a trial. -/
theorem trials (hK : Body K) : Trials K := by
  intro a ha h hh t g hg hd r hr P hP u hc
  have hm := freeEquation K a ha h hh t g hg hd r hr
  have hu := free_regular hh t r hg
  rw [← cost_adjoint] at hc
  obtain ⟨ht, hg', hflux⟩ := error_sources hr hP (reversed_measurable hh t) hc
  obtain ⟨B, hB, hb⟩ := error_majorant hg hP
  obtain ⟨he, he'⟩ := error_regular hr hP hB hb hg'
  exact ⟨⟨_, trial_admissible hK ha.1 hP hu he⟩, hm, ht, hflux,
    correction_parts hr (fun _ hs => hP.smooth_error hs) hP.time hP.deriv he' ht hg' _⟩

/-- The precise Lemma 3 input used by Capacity. Its coefficient is
4(k+1). Neither evolution hypothesis mentions stream cutoffs. -/
theorem exteriorEnergy (hK : Body K) (ht : Testing K) (hd : Adjoint.Diagonal K T)
    (hv : AdjointEquation K T) : Capacity.ExteriorEnergy K T :=
  exteriorEnergy_of_trials ht hd hv (trials hK)

end Finn.EnergyTest
