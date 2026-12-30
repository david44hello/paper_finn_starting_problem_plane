-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.OneWindow

theorem short_control {a b L : ℝ} (hab : a ≤ b) (hL : 1 ≤ L)
    (f : ℝ → ℝ) (hc : ContinuousOn f (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hs : 8*L^2*f a < 1)
    (h : ∀ t ∈ Icc a b, ∀ M : ℝ, (∀ r ∈ Icc a t, f r ≤ M) →
      f t ≤ L * f a + M/4 + L*M^2) :
    ∀ t ∈ Icc a b, f t ≤ 2*L*f a := by
  let c : ℝ := 1 / (4 * L)
  have hpos : 0 < 4 * L := by linarith
  have hsmall : 2 * L * f a < c := by
    change 2 * L * f a < 1 / (4 * L)
    apply (lt_div_iff₀ hpos).2
    calc
      2 * L * f a * (4 * L) = 8 * L ^ 2 * f a := by ring
      _ < 1 := hs
  have ha0 : 0 ≤ f a := hn a ⟨le_rfl, hab⟩
  have hstart : f a < c := by
    apply lt_of_le_of_lt _ hsmall
    nlinarith only [ha0, mul_le_mul_of_nonneg_right hL ha0]
  have hcontrol : ∀ t ∈ Icc a b, (∀ r ∈ Icc a t, f r ≤ c) →
      ∀ r ∈ Icc a t, f r ≤ 2 * L * f a := by
    intro t ht hbound
    have hsub : Icc a t ⊆ Icc a b := by
      intro r hr
      exact ⟨hr.1, hr.2.trans ht.2⟩
    have hne : (Icc a t).Nonempty := ⟨a, le_rfl, ht.1⟩
    obtain ⟨x, hx, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn hne (hc.mono hsub)
    have hmax' : ∀ r ∈ Icc a t, f r ≤ f x := by
      intro r hr
      exact hmax hr
    have hest : f x ≤ L * f a + f x / 4 + L * (f x) ^ 2 := by
      apply h x (hsub hx) (f x)
      intro r hr
      exact hmax' r ⟨hr.1, hr.2.trans hx.2⟩
    have hxc : f x * (4 * L) ≤ 1 :=
      (le_div_iff₀ hpos).1 (hbound x hx)
    have hquad := mul_le_mul_of_nonneg_right hxc (hn x (hsub hx))
    have hxle : f x ≤ 2 * L * f a := by
      nlinarith only [hest, hquad]
    intro r hr
    exact (hmax' r hr).trans hxle
  have hhit : ∀ r ∈ Icc a b, c ≤ f r →
      ∃ s ∈ Icc a r, f s = c := by
    intro r hr hcr
    have hsub : Icc a r ⊆ Icc a b := by
      intro x hx
      exact ⟨hx.1, hx.2.trans hr.2⟩
    exact intermediate_value_Icc hr.1 (hc.mono hsub) ⟨hstart.le, hcr⟩
  apply hcontrol b ⟨hab, le_rfl⟩
  intro t ht
  by_contra! hct
  obtain ⟨s, hs', hsc⟩ := hhit t ht hct.le
  let : CompactSpace (Icc a b) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let A : Set (Icc a b) := {x | f (x : ℝ) = c}
  have hcont : Continuous (fun x : Icc a b => f (x : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mp hc
  have hclosed : IsClosed A := by
    exact isClosed_eq hcont
      (show Continuous (fun _ : Icc a b => c) from continuous_const)
  have hne : A.Nonempty :=
    ⟨⟨s, hs'.1, hs'.2.trans ht.2⟩, hsc⟩
  have hval : ContinuousOn (fun x : Icc a b => (x : ℝ)) A :=
    continuous_subtypeVal.continuousOn
  obtain ⟨u, hu, hmin⟩ := hclosed.isCompact.exists_isMinOn hne hval
  change f (u : ℝ) = c at hu
  have hpre : ∀ r ∈ Icc a (u : ℝ), f r ≤ c := by
    intro r hr
    by_contra! hgt
    have hrb : r ∈ Icc a b :=
      ⟨hr.1, hr.2.trans u.property.2⟩
    obtain ⟨v, hv, heq⟩ := hhit r hrb hgt.le
    have hvb : v ∈ Icc a b :=
      ⟨hv.1, hv.2.trans hrb.2⟩
    have hvA : (⟨v, hvb⟩ : Icc a b) ∈ A := heq
    have huv : (u : ℝ) ≤ v := hmin hvA
    have hru : r = (u : ℝ) :=
      le_antisymm hr.2 (huv.trans hv.2)
    exact hgt.ne (by rw [hru, hu])
  have hule : f (u : ℝ) ≤ 2 * L * f a :=
    hcontrol u u.property hpre u ⟨u.property.1, le_rfl⟩
  exact (lt_of_le_of_lt hule hsmall).ne hu

end Finn.OneWindow
