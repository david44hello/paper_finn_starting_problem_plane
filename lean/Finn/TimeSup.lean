-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.TimeSup

private theorem running_sup_spec (e : ℝ → ℝ) (he : ContinuousOn e (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ r ∈ Icc (0 : ℝ) t, sSup (e '' Icc 0 t) = e r ∧
      ∀ s ∈ Icc (0 : ℝ) t, e s ≤ e r := by
  have hne : (Icc (0 : ℝ) t).Nonempty := ⟨t, ht, le_rfl⟩
  have hc : ContinuousOn e (Icc 0 t) := he.mono (fun _ hx => hx.1)
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hg : IsGreatest (e '' Icc 0 t) (e r) := by
    refine ⟨⟨r, hr, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hmax hs
  exact ⟨r, hr, hg.csSup_eq, fun _ hs => hmax hs⟩

theorem running_sup_continuous (e : ℝ → ℝ) (he : ContinuousOn e (Ici 0)) :
    ContinuousOn (fun t => sSup (e '' Icc 0 t)) (Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (he t ht) (ε / 2) (half_pos hε)
  have hcomp : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      dist a t < δ → dist b t < δ →
      sSup (e '' Icc 0 a) - sSup (e '' Icc 0 b) < ε := by
    intro a b ha hb hat hbt
    obtain ⟨r, hr, her, _⟩ := running_sup_spec e he ha
    obtain ⟨s, _, hes, hmax⟩ := running_sup_spec e he hb
    rw [her, hes]
    by_cases hrb : r ≤ b
    · exact lt_of_le_of_lt (sub_nonpos.mpr (hmax r ⟨hr.1, hrb⟩)) hε
    have hrt : dist r t < δ := by
      rw [Real.dist_eq, abs_lt] at hat hbt ⊢
      constructor <;> linarith [hr.2]
    have hret : dist (e r) (e t) < ε / 2 :=
      hclose (show r ∈ Ici (0 : ℝ) from hr.1) hrt
    have hbet : dist (e b) (e t) < ε / 2 :=
      hclose (show b ∈ Ici (0 : ℝ) from hb) hbt
    rw [Real.dist_eq, abs_lt] at hret hbet
    linarith [hmax b ⟨hb, le_rfl⟩]
  refine ⟨δ, hδ, ?_⟩
  intro x hx hxt
  have htt : dist t t < δ := by simpa using hδ
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hcomp t x ht hx htt hxt]
  · exact hcomp x t hx ht hxt htt

end Finn.TimeSup
