-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.Fields

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Finn.GraphInward

/-- Along any short segment in the chart on which the directional
derivative is negative, the defining function strictly decreases. -/
private theorem decrease {V : Set Plane} (hV : IsOpen V) {ρ : Plane → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ V) {y v : Plane} {t : ℝ} (ht : 0 < t)
    (hseg : ∀ s ∈ Icc (0 : ℝ) t, y + s • v ∈ V ∧ fderiv ℝ ρ (y + s • v) v < 0) :
    ρ (y + t • v) < ρ y := by
  let F (s : ℝ) := ρ (y + s • v)
  let D (s : ℝ) := fderiv ℝ ρ (y + s • v) v
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : HasDerivAt F (D s) s := by
    have hline := ((hasDerivAt_id' s).smul_const v).const_add y
    rw [one_smul] at hline
    have h := hρ.contDiffAt (hV.mem_nhds (hseg s hs).1)
    exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hline
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F D ht
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hn : D s < 0 := (hseg s (Ioo_subset_Icc_self hs)).2
  rw [he, div_lt_iff₀ (sub_pos.mpr ht), zero_mul, sub_lt_zero] at hn
  simpa [F] using hn

/-- A product neighborhood of (x,0) gives one displacement interval
that works simultaneously for all starting points near x. -/
private theorem inward_body {K : Set Plane} (hK : Body K) {x : Plane} (hx : x ∈ frontier K) :
    ∃ (U : Set Plane) (v : Plane) (δ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < δ ∧
      ∀ y ∈ U ∩ K, ∀ t ∈ Ioc (0 : ℝ) δ, y + t • v ∈ interior K := by
  obtain ⟨V, hV, hxV, ρ, hρ, _, hd, hside⟩ := hK.2.2.2.2.2 x hx
  obtain ⟨v, hv⟩ : ∃ v : Plane, fderiv ℝ ρ x v < 0 := by
    by_contra! h
    apply hd
    refine ContinuousLinearMap.ext fun w => ?_
    change fderiv ℝ ρ x w = 0
    exact le_antisymm (by simpa using h (-w)) (h w)
  have hc : ContinuousAt (fun z => fderiv ℝ ρ z v) x :=
    ((hρ.contDiffAt (hV.mem_nhds hxV)).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const
  have hp : Tendsto (fun p : Plane × ℝ => p.1 + p.2 • v) (𝓝 (x, 0)) (𝓝 x) := by
    have h : Continuous (fun p : Plane × ℝ => p.1 + p.2 • v) := by fun_prop
    simpa using h.tendsto (x, (0 : ℝ))
  have hgood : ∀ᶠ p : Plane × ℝ in 𝓝 (x, 0),
      p.1 + p.2 • v ∈ V ∧ fderiv ℝ ρ (p.1 + p.2 • v) v < 0 :=
    hp.eventually ((hV.eventually_mem hxV).and (hc.eventually (gt_mem_nhds hv)))
  obtain ⟨U, I, hU, hxU, hI, h0, hsub⟩ := mem_nhds_prod_iff'.mp hgood
  obtain ⟨δ, hδ, hδI⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hI.mem_nhds h0))
  refine ⟨U, v, δ, hU, hxU, hδ, ?_⟩
  rintro y ⟨hy, hyK⟩ t ht
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      y + s • v ∈ V ∧ fderiv ℝ ρ (y + s • v) v < 0 :=
    hsub (show (y, s) ∈ U ×ˢ I from ⟨hy, hδI ⟨hs.1, hs.2.trans ht.2⟩⟩)
  have hyV : y ∈ V := by simpa using (hseg 0 ⟨le_rfl, ht.1.le⟩).1
  have hzV := hV.mem_nhds (hseg t ⟨ht.1.le, le_rfl⟩).1
  have hn := (decrease hV hρ ht.1 hseg).trans_le ((hside y hyV).mp hyK)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hzV, (hρ.continuousOn.continuousAt hzV).eventually (gt_mem_nhds hn)]
    with z hz hz'
  exact (hside z hz).mpr (le_of_lt hz')

/-- Near each boundary point of the scaled obstacle, one fixed direction
pushes every nearby point of the obstacle strictly inside for all sufficiently
small positive times, including the upper endpoint. -/
theorem inward {K : Set Plane} (hK : Body K) {a : ℝ} (ha : 0 < a) {x : Plane}
    (hx : x ∈ frontier ((exterior K a)ᶜ)) :
    ∃ (U : Set Plane) (v : Plane) (δ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < δ ∧
      ∀ y ∈ U ∩ (exterior K a)ᶜ, ∀ t ∈ Ioc (0 : ℝ) δ,
        y + t • v ∈ interior ((exterior K a)ᶜ) := by
  have hs : IsHomeomorph (fun z : Plane => a • z) := isHomeomorph_smul₀ ha.ne'
  rw [exterior, compl_compl, ← hs.image_frontier] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨U, v, δ, hU, hzU, hδ, hpush⟩ := inward_body hK hz
  rw [exterior, compl_compl, ← hs.image_interior]
  refine ⟨(fun w : Plane => a • w) '' U, a • v, δ, hs.isOpenMap _ hU,
    mem_image_of_mem _ hzU, hδ, ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hyK⟩ t ht
  refine ⟨y + t • v, hpush y ⟨hy, hs.bijective.injective.mem_set_image.mp hyK⟩ t ht, ?_⟩
  exact (smul_add a y (t • v)).trans (congrArg (a • y + ·) (smul_comm a t v))

end Finn.GraphInward
