-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildBound
public import Finn.DualMildLimit
public import Finn.DualMildTrace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! Section 6, weak-to-mild for a finite energy field on (s,t).
At the endpoints only L² solenoidal data are needed. All operator
identities used for the inhomogeneous term are at positive lags. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection} {a s t : ℝ}
  {z b : Flow} {F G : Stress} {h : Speed} {f g : Field}

theorem datum_congr (hf : Datum Ω f) (he : f =ᵐ[dx Ω] g) : Datum Ω g := by
  refine ⟨hf.1.ae_eq he, fun φ hφ => ?_⟩
  rw [← hf.2 φ hφ]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

theorem forward_datum (hw : Window K T) (hc : Window.Composition K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hst : s < t)
    (hf : Datum (exterior K a) f) : Datum (exterior K a) (T.forward a h t s f) := by
  have hs := hc.1 false 2 (by norm_num) a ha h hh s t hst f
    (by simpa [Window.velocity, Datum] using hf)
  exact ⟨(Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh hst hf.1 hf.2).1, hs.2.1⟩

private theorem response_datum (hw : Window K T) (hc : Window.Composition K T)
    (hq : Window.Helmholtz K P) (hp : Tested.ProjectionLaws K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hs : 0 ≤ s)
    (hb : MemLp (Function.uncurry b) 2 (cylinder (exterior K a) t))
    (hf : MemLp (Function.uncurry F) 2 (cylinder (exterior K a) t)) :
    ∀ᵐ u ∂volume.restrict (Ioo s t), Datum (exterior K a) (response T a h t b F u) := by
  obtain ⟨_,_,hproj⟩ := hq 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hproj
  have hl := Measure.restrict_mono_set (volume : Measure ℝ) (Ioo_subset_Ioo_left (b := t) hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hl (slices hb),
    ae_mono hl (slices hf)] with u hu hu₁ hu₂
  obtain ⟨hm,hsol,_⟩ := hproj a ha (b u) hu₁
  have hd := datum_congr (forward_datum hw hc ha hh hu.2 ⟨hm,hsol⟩)
    ((hp a ha h hh u t hu.2).2 (b u) hu₁).symm
  have hF : Datum (exterior K a) (T.divergence a h t u (F u)) :=
    ⟨Tested.divergence_mem hw ha hh hu.2 hu₂,
      (hc.2 2 le_rfl a ha h hh u t hu.2 (F u) (by simpa [Window.stress] using hu₂)).2.1⟩
  exact ⟨hF.1.add hd.1, by simpa only [one_smul] using! Lift.solenoidal_add_smul hF hd 1⟩

/-- L² terminal tests, with the quantitative absolute time-integral bound.
The cost is √(t−s) times the L² norm of the body force plus the L²
matrix norm of the stress on the original energy cylinder. -/
theorem testedL2_at (ht : Testing K) (hw : Window K T) (hc : Window.Composition K T)
    (hq : Window.Helmholtz K P) (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (hi : Adjoint.Diagonal K T) (hv : OrbitEquation K T a h t (t-s)) (hgrad : Gradient K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hden : Density (exterior K a))
    (hh : MeasurableSpeed h) (hs : 0 ≤ s) (hst : s < t)
    (hz : Admissible (exterior K a) t z G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder (exterior K a) t))
    (hf : MemLp (Function.uncurry F) 2 (cylinder (exterior K a) t))
    (ez : OnInterval (exterior K a) s t h z b F)
    (hg : MemLp g 2 (dx (exterior K a))) :
    let Ω := exterior K a
    let w := integralTest Ω (response T a h t b F) g
    IntegrableOn w (Ioo s t) ∧
    (∫⁻ u in Ioo s t, ‖w u‖ₑ) ≤ cost Ω s t b F * eLpNorm g 2 (dx Ω) ∧
    pairing Ω (z t) g = pairing Ω (T.forward a h t s (z s)) g + ∫ u in Ioo s t, w u := by
  have h0 : s ∈ Icc 0 t := ⟨hs,hst.le⟩
  have h1 : t ∈ Icc 0 t := ⟨hs.trans hst.le,le_rfl⟩
  refine extend hden (cost_finite hb hf s) ⟨hz.mem h1,hz.sol t h1⟩
    (forward_datum hw hc ha hh hst ⟨hz.mem h0,hz.sol s h0⟩)
    (response_datum hw hc hq hp ha hh hs hb hf) (fun q hq' => ?_) hg
  obtain ⟨hint,he⟩ := compact_test ht hw hq hd hp hi hv hgrad ha hh hs hst hz hb hf ez hq'
  exact ⟨hint, response_bound ht hw hq hd hp hi hv hgrad ha hh hs hst hb hf hq', he⟩

/-- Apply the one-interval result with the single-datum adjoint law. -/
theorem testedL2 (ht : Testing K) (hw : Window K T) (hc : Window.Composition K T)
    (hq : Window.Helmholtz K P) (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (hi : Adjoint.Diagonal K T) (hv : AdjointEquation K T) (hgrad : Gradient K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hden : Density (exterior K a))
    (hh : MeasurableSpeed h) (hs : 0 ≤ s) (hst : s < t)
    (hz : Admissible (exterior K a) t z G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder (exterior K a) t))
    (hf : MemLp (Function.uncurry F) 2 (cylinder (exterior K a) t))
    (ez : OnInterval (exterior K a) s t h z b F)
    (hg : MemLp g 2 (dx (exterior K a))) :
    let Ω := exterior K a
    let w := integralTest Ω (response T a h t b F) g
    IntegrableOn w (Ioo s t) ∧
    (∫⁻ u in Ioo s t, ‖w u‖ₑ) ≤ cost Ω s t b F * eLpNorm g 2 (dx Ω) ∧
    pairing Ω (z t) g = pairing Ω (T.forward a h t s (z s)) g + ∫ u in Ioo s t, w u :=
  testedL2_at ht hw hc hq hd hp hi (fun q hq' =>
    hv a ha h hh t q hq'.1 hq'.2 (t-s) (sub_pos.mpr hst))
    hgrad ha hden hh hs hst hz hb hf ez hg

/-- The weak-to-mild input to the restart and lift arguments. -/
theorem linearMild (ht : Testing K) (hw : Window K T) (hc : Window.Composition K T)
    (hq : Window.Helmholtz K P) (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (hi : Adjoint.Diagonal K T) (hv : AdjointEquation K T) (hgrad : Gradient K T P)
    (hden : ∀ a ∈ Ioc (0:ℝ) (1/4), Density (exterior K a)) :
    RestartNorm.LinearMild K T := by
  intro a ha h hh s t hs hst z b F G Ω hz hb hf ez g hg
  obtain ⟨hint,_,he⟩ := testedL2 ht hw hc hq hd hp hi hv hgrad ha (hden a ha)
    hh hs hst hz hb hf ez (smooth_mem hg)
  exact ⟨hint,he⟩

/-- With the Section 6 existence input even compact solenoidal density
is a consequence. No additional hypothesis on the domain test space
or time integration by parts is needed. -/
theorem linearMild_of_existence (ht : Testing K) (hw : Window K T)
    (hc : Window.Composition K T) (hq : Window.Helmholtz K P) (hd : Window.Duality K T P)
    (hp : Tested.ProjectionLaws K T P) (hi : Adjoint.Diagonal K T)
    (hv : AdjointEquation K T) (hgrad : Gradient K T P) (hx : InitialPerturb.Existence K) :
    RestartNorm.LinearMild K T :=
  linearMild ht hw hc hq hd hp hi hv hgrad (density_of_existence ht hx)

end Finn.DualMild
