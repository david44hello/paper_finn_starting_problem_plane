-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestWindow
public import Finn.EnergyUniqueDifference

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

open Capacity

variable {Ω K : Set Plane} {r k a t τ : ℝ} {u v e : Flow} {G H : Stress}
  {d h : Speed} {T : Evolution} {g : Field} {P : Cut}

theorem inner_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → Vec}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p => inner ℝ (f p) (g p)) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

/-- Subtraction in the zero-trace energy space uses the same gradient
as the weak equation. -/
theorem Admissible.sub (hv : Admissible Ω r v G) (hu : Admissible Ω r u H) :
    Admissible Ω r (v - u) (G - H) := by
  refine ⟨hv.meas.sub hu.meas,
    lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hv.bounded, hu.bounded⟩),
    hv.grad.sub hu.grad, ?_, ?_, ?_⟩
  · exact iSup₂_le fun s hs => (eLpNorm_sub_le (by norm_num)).trans
      (add_le_add (le_biSup (fun s => eLpNorm (v s) 2 (dx Ω)) hs)
        (le_biSup (fun s => eLpNorm (u s) 2 (dx Ω)) hs))
  · filter_upwards [hv.trace, hu.trace] with s hs hs'
    exact EnergyUnique.zeroTrace_sub hs hs'
  · intro s hs
    simpa only [Pi.sub_apply, neg_smul, one_smul, sub_eq_add_neg] using
      Lift.solenoidal_add_smul (Ω := Ω) ⟨hv.mem hs, hv.sol s hs⟩
        ⟨hu.mem hs, hu.sol s hs⟩ (-1)
  · intro f hf
    refine ((hv.weak f hf).sub (hu.weak f hf)).congr fun s hs => ?_
    simp only [pairing, Pi.sub_apply, inner_sub_left]
    rw [integral_sub (inner_integrable (hv.mem hs) hf) (inner_integrable (hu.mem hs) hf)]

def reversed (h : Speed) (t : ℝ) : Speed := fun s => -h (t - s)

theorem reversed_bound (hh : MeasurableSpeed h) (t s : ℝ) : |reversed h t s| ≤ 1 := by
  rw [reversed, abs_neg, abs_of_nonneg (hh.2 _).1]
  exact (hh.2 _).2

theorem reversed_measurable (hh : MeasurableSpeed h) (t : ℝ) : Measurable (reversed h t) :=
  (hh.1.comp (measurable_const.sub measurable_id)).neg

/-- Qualitative hypothesis on the exterior evolution. Only the homogeneous
equation and its solution class are required, independently of any cut. -/
def AdjointEquation (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ g : Field,
    SmoothTest (exterior K a) g → (∀ y, divV g y = 0) → ∀ r : ℝ, 0 < r →
    let Ω := exterior K a
    let v := fun s => T.adjoint a h t (t-s) g
    (∃ G, Admissible Ω r v G) ∧ Momentum Ω (Ioo 0 r) (reversed h t) v 0

/-- A smooth comparison field and the L² data in the equation for its
error. There is no exterior evolution in this condition. -/
structure Trial (Ω : Set Plane) (r : ℝ) (d : Speed) (u φ : Flow) : Prop where
  adm : ∃ H, Admissible Ω r φ H
  equation : Momentum Ω (Ioo 0 r) d u 0
  body : MemLp (Function.uncurry (timeSource (u - φ))) 2 (cylinder Ω r)
  stress : MemLp (Function.uncurry (flux d (u - φ))) 2 (cylinder Ω r)
  parts : Forced Ω r d (u - φ) (timeSource (u - φ)) (flux d (u - φ))

/-- Exact forced identity for the difference of the adjoint and the
comparison field. Its right side uses derivatives of the free-flow error. -/
theorem forced_identity {φ : Flow} (ht : Testing K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hr : 0 < r) (hh : MeasurableSpeed h)
    (hv : Admissible (exterior K a) r v G)
    (hm : Momentum (exterior K a) (Ioo 0 r) (reversed h t) v 0)
    (hp : Trial (exterior K a) r (reversed h t) u φ) :
    ∃ J, Admissible (exterior K a) r (v - φ) J ∧
      ∀ s ∈ Icc 0 r, Balance (exterior K a) (v - φ) (timeSource (u - φ))
        (flux (reversed h t) (u - φ)) J s := by
  obtain ⟨H, hH⟩ := hp.adm
  have hsub := hv.sub hH
  have h := compare_equations hm hp.equation hp.parts
  rw [sub_sub_cancel] at h
  exact ⟨G - H, hsub, ht a ha r hr _ (reversed_measurable hh t)
    (reversed_bound hh t) _ _ _ _ hsub hp.body hp.stress h⟩

/-- The constant depends only on the window length. -/
def factor (k : ℝ) := 2 * (2 * k + 2)

/-- The only information about cuts needed here is that at finite cost
they give admissible smooth comparisons. No size bound on a trial is used. -/
def Trials (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ g : Field,
    SmoothTest (exterior K a) g → (∀ y, divV g y = 0) → ∀ r : ℝ, 0 < r →
    ∀ P : Cut, P.Valid a r (fun s => freeAdjoint h t s g) →
    let u := fun s => freeAdjoint h t s g
    forcing (exterior K a) h t r (P.error u) < ⊤ →
    Trial (exterior K a) r (reversed h t) u P.phi

theorem valid_shorten (hP : P.Valid a k u) (hr : r ≤ k) : P.Valid a r u := by
  have hs : Icc (0 : ℝ) r ⊆ Icc 0 k := Icc_subset_Icc_right hr
  refine ⟨hP.smooth, hP.inner, hP.outer, fun s h => hP.spatial s (hs h),
    fun s h => hP.normalized s (hs h), fun s h => hP.represents s (hs h), ?_, ?_⟩
  · intro y
    obtain ⟨L, hL⟩ := hP.time y
    exact ⟨L, hL.mono hs⟩
  · exact ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo_right hr)) hP.deriv

theorem energyAt (ht : Testing K) (hd : Adjoint.Diagonal K T) (hv : AdjointEquation K T)
    (hc : Trials K) (hk : 0 < k) (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0)
    (hP : P.Valid a k (fun s => freeAdjoint h t s g)) (hτ : τ ∈ Icc 0 k) :
    EnergyAt K T a h t g P (factor k) τ := by
  let Ω := exterior K a
  let v := fun s => T.adjoint a h t (t-s) g
  let u := fun s => freeAdjoint h t s g
  let e := P.error u
  have hi : kinetic Ω (v - P.phi) 0 = eLpNorm (g - P.phi 0) 2 (dx Ω) ^ 2 := by
    have hv₀ : v 0 =ᵐ[dx Ω] g := by simpa [v] using hd a ha h hh t g hg hdiv
    exact congrArg (fun x : ℝ≥0∞ => x ^ 2)
      (eLpNorm_congr_ae (hv₀.sub (EventuallyEq.rfl (f := P.phi 0))))
  change kinetic Ω (v - P.phi) τ ≤ ENNReal.ofReal (factor k) *
    (eLpNorm (g - P.phi 0) 2 (dx Ω) ^ 2 + forcing Ω h t τ e)
  have hone : 1 ≤ ENNReal.ofReal (factor k) := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ factor k by unfold factor; linarith)
  rcases hτ.1.eq_or_lt with hz|hr
  · subst τ
    rw [hi]
    exact le_trans (le_add_right le_rfl) (le_mul_of_one_le_left bot_le hone)
  by_cases hf : forcing Ω h t τ e = ⊤
  · rw [hf, add_top, ENNReal.mul_top (zero_lt_one.trans_le hone).ne']
    exact le_top
  obtain ⟨⟨G, hG⟩, hm⟩ := hv a ha h hh t g hg hdiv τ hr
  have hp := hc a ha h hh t g hg hdiv τ hr P (valid_shorten hP hτ.2) (lt_top_iff_ne_top.mpr hf)
  obtain ⟨J, hj, hb⟩ := forced_identity ht ha hr hh hG hm hp
  have hs := window hk hτ.2 hj hb (2 * k + 2) (by linarith)
    (cost (reversed h t) e) (cost_bound hk (reversed h t) e)
  rw [show (∫⁻ s in Ioo 0 τ, ∫⁻ y, cost (reversed h t) e s y ∂dx Ω) =
    forcing Ω h t τ e from cost_adjoint h t τ e Ω, hi] at hs
  exact (le_biSup (kinetic Ω (v - P.phi)) (right_mem_Icc.mpr hr.le)).trans hs

theorem exteriorEnergy_of_trials (ht : Testing K) (hd : Adjoint.Diagonal K T)
    (hv : AdjointEquation K T) (hc : Trials K) : ExteriorEnergy K T := by
  intro k hk
  refine ⟨factor k, by unfold factor; positivity, ?_⟩
  intro a ha h hh t g hg hdiv P hP τ hτ
  exact energyAt ht hd hv hc hk ha hh hg hdiv hP hτ

end Finn.EnergyTest
