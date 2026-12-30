-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.InteriorRepresentative
public import Finn.InteriorFour
public import Finn.VolterraBuild
public import Finn.VolterraRestartBridge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.InteriorLift

open Window VolterraSpace VolterraSelect
variable {K : Set Plane} {T S : Evolution} {P : Projection}
  {a t : ℝ} {d : Speed} {f : Field}

local instance factTwoWindow : Fact (1 ≤ ENNReal.ofReal 2) := exponent_fact one_lt_two

/-- Qualitative and finite-time estimates for the zero-speed Stokes
family. None of these estimates has to be uniform in the scale. -/
structure StokesRegular (K : Set Plane) (T : Evolution) (P : Projection) : Prop where
  zero : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t : ℝ, s < t → ∀ q : ℝ, 1 < q → q ≤ 2 →
    ∀ f, Good (exterior K a) q f → ContDiffOn ℝ 1 (T.forward a 0 t s f) (exterior K a)
  four : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ k : ℝ, 0 < k → InteriorFour.Stokes24 K T a k
  smooth : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∃ (Y : Type) (_ : NormedAddCommGroup Y)
    (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y), Nonempty (Smoothing K T P a Y)

theorem from_two (D : Inputs K T P a 2) (hs : StokesRegular K T P)
    (hr : VolterraRestart.Laws K T P a 2) (hd : Drift d)
    (hf : Good (exterior K a) 2 f) (ht : 0 < t) :
    Regular (exterior K a) (D.reconstruct d f (D.solution d f) false 0 t) := by
  obtain ⟨Y,_,_,_,⟨W⟩⟩ := hs.smooth a D.scale
  have hy := (D.solution_spec hd hf).1
  refine regular_two D W hr hd hf hy ht ?_
  obtain ⟨L,hL,h⟩ := InteriorFour.gain D (hs.four a D.scale t ht) ht
  let M := eLpNorm f 2 (dx (exterior K a))
  have hm : M < ⊤ := by
    simpa only [ENNReal.ofReal_ofNat] using hf.1.eLpNorm_lt_top
  refine ⟨L * M.toReal + 1, by positivity, ?_⟩
  intro u hu
  obtain ⟨_,h₁,h₂⟩ := h hd hf hy u hu
  have hpos := hu.1
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.ne) h₂
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at he
  exact ⟨h₁,he.trans (by rw [mul_right_comm]; gcongr; exact le_add_of_nonneg_right zero_le_one)⟩

theorem interior (hs : Stokes K T) (hp : Helmholtz K P)
    (L : VolterraBridge.LowStokes K T P) (H : VolterraRestart.LowLaws K T P)
    (hr : StokesRegular K T P) (hbuild : T = build K S P) :
    VolterraBridge.Interior K T := by
  subst T
  intro b a ha h hh s t hst q hq hq' f hf
  have ht := sub_pos.mpr hst
  let := exponent_fact hq
  have D := L.inputs hs hp ha hq hq'
  have R := L.inputs hs hp ha one_lt_two le_rfl
  have reg (d : Speed) (hd : Drift d) :
      ContDiffOn ℝ 1 (choose K (base S) P a d f (t-s)) (exterior K a) := by
    have H' := regular_low R D L (H a ha _ hq hq')
      (fun _ hd' _ hf' _ ht' => from_two R hr (H a ha 2 one_lt_two le_rfl) hd' hf' ht') hd hf ht
    have hval : Value K (build K S P) P a d f (t-s)
        (D.reconstruct d f (D.solution d f) false 0 (t-s)) := .low D hf
    exact choose_regular ht hval.of_build H'
  cases b
  · by_cases hz : h = 0
    · subst h
      exact hr.zero a ha s t hst q hq hq' f hf
    · simpa only [flow,Bool.false_eq_true,↓reduceIte,build,run,ite_eq_right hz] using
        reg _ (signed_drift hh false s)
  · simpa only [flow,ite_true,build,neg_neg,neg_sub_neg] using reg _ (signed_drift hh true s)

end Finn.InteriorLift
