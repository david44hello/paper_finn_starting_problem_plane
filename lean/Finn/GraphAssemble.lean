-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.GraphCover
public import Finn.GraphShift
public import Finn.GraphInward
public import Finn.GraphMollify
public import Finn.CutoffDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.GraphApprox


open scoped ContDiff
open Finn.Geometry
variable {B C Ω : Set Plane} {v : Field} {D : Force} {x z : Plane}

/-- In each approximation first reserve a compact set depending on the
shift. No uniform lower bound for the width of a zero region is needed. -/
theorem shift (hv : MemLp v 2 volume) (hD : MemLp D 2 volume) (p : Patch B)
    (h : ∀ t ∈ Ioc (0:ℝ) p.δ, Fits v D (p.keep C (t • p.d))) :
    Fits v D C := by
  let t := fun n => min (size n) p.δ
  have ht (n : ℕ) : t n ∈ Ioc (0:ℝ) p.δ := ⟨lt_min (size_pos n) p.pos,min_le_right _ _⟩
  let z := fun n => t n • p.d
  have hz : Tendsto z atTop (𝓝 0) := by
    have hl : Tendsto t atTop (𝓝 0) :=
      tendsto_const_nhds.squeeze size_lim (fun n => (ht n).1.le) fun _ => min_le_left _ _
    simpa only [zero_smul] using hl.smul_const p.d
  choose u hc hs hd h₁ h₂ using fun n =>
    h _ (ht n) _ (ENNReal.ofReal_pos.mpr (size_pos n))
  choose ψ hψ _ he using fun n => Cutoff.exists_stream (hc n) (hs n)
  have hshift := GraphShift.limits p.smooth hψ hv hD
    (tends (fun n => by rw [he]; exact h₁ n))
    (tends (fun n => by rw [he]; exact h₂ n)) hz
  refine fits_of_limit (u := fun n => streamVelocity (p.move (ψ n) (z n))) ?_
    hshift.1 hshift.2
  intro n
  have he' := p.smooth_move (hψ n) (z n)
  exact ⟨smooth_streamVelocity he',divV_streamVelocity he',
    p.protect (hψ n) (by rw [he]; exact hd n)⟩

theorem whole {K : Set Plane} (hK : Body K) {a : ℝ} (ha : 0 < a)
    (hz : ZeroTrace (exterior K a) v D) (hs : Solenoidal (exterior K a) v) :
    Fits ((exterior K a).indicator v) ((exterior K a).indicator D) (exterior K a)ᶜ := by
  have hk : IsCompact (exterior K a)ᶜ := by
    rw [exterior,compl_compl]
    exact hK.2.2.1.image (by fun_prop)
  have ho := hk.isClosed.isOpen_compl
  rw [compl_compl] at ho
  refine cover hk ?_ _ ?_ ?_
  · intro x hx
    obtain ⟨U,d,δ,hU,hx',hδ,he⟩ := GraphInward.inward hK ha hx
    exact patch hU hx' hδ he
  · intro C hc hsub
    obtain ⟨u,hu,h₁,h₂⟩ := GraphMollify.approx ho hc hsub hz hs
    exact fits_of_limit (fun n => ⟨(hu n).1,(hu n).2.1,(hu n).2.2.1⟩) h₁ h₂
  intro C _ _ p h
  exact shift ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hz.1)
    ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hz.2.1) p h

end Finn.GraphApprox
