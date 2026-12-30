-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.EnergyUnique

/-! The zero-data integral form of Gronwall's inequality. Local boundedness
is enough for the unknown. In particular continuity of an L² norm is not
needed to conclude pointwise vanishing. -/

variable {A D : ℝ → ℝ≥0∞} {s T : ℝ}

private theorem small_interval (hs : 0 ≤ s) (hT : s < T)
    (hA : (∫⁻ r in Ioo 0 T, A r) < ⊤) :
    ∃ t > s, (∫⁻ r in Ioo s t, A r) < 1 := by
  have hvol : Tendsto ((volume.restrict (Ioo 0 T)) ∘ (fun t => Ioo s t))
      (𝓝[>] s) (𝓝 0) := by
    have hl : Tendsto (fun t => volume (Ioo s t)) (𝓝[>] s) (𝓝 0) := by
      simp_rw [Real.volume_Ioo]
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi s)
        (ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt :
        Tendsto (fun t => ENNReal.ofReal (t - s)) (𝓝[>] s) (𝓝 (ENNReal.ofReal (s - s))))
    exact tendsto_const_nhds.squeeze hl (fun _ => bot_le)
      (fun t => Measure.restrict_le_self (Ioo s t))
  have hlim := tendsto_setLIntegral_zero hA.ne hvol
  have hst : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  have htT : ∀ᶠ t in 𝓝[>] s, t < T := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)
  obtain ⟨t, ht, ht', hsmall⟩ := (hst.and
    (htT.and (hlim.eventually (gt_mem_nhds zero_lt_one)))).exists
  rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo hs ht'.le)] at hsmall
  exact ⟨t, ht, hsmall⟩

private theorem vanish_interval (hs : 0 ≤ s) (hst : s < T)
    (hA : (∫⁻ r in Ioo s T, A r) < 1)
    (hD : (⨆ t ∈ Icc 0 T, D t) < ⊤)
    (hi : ∀ t ≥ 0, D t ≤ ∫⁻ r in Ioo 0 t, A r * D r)
    (hp : ∀ r ∈ Ioo 0 s, D r = 0) :
    ∀ t ∈ Icc 0 T, D t = 0 := by
  let M := ⨆ t ∈ Icc 0 T, D t
  have hz : (∫⁻ r in Ioo 0 s, A r * D r) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [hp r hr, mul_zero]
  have hb : M ≤ (∫⁻ r in Ioo s T, A r) * M := by
    refine iSup₂_le fun t ht => (hi t ht.1).trans ?_
    refine (lintegral_mono' (Measure.restrict_mono_set volume
      (Ioo_subset_Ioo_right ht.2)) le_rfl).trans ?_
    rw [restrict_Ioo_eq_restrict_Ioc, ← Ioc_union_Ioc_eq_Ioc hs hst.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      ← restrict_Ioo_eq_restrict_Ioc, hz, zero_add, ← restrict_Ioo_eq_restrict_Ioc,
      ← lintegral_mul_const' _ _ hD.ne]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_le_mul_right (le_biSup D (show r ∈ Icc 0 T from
      ⟨hs.trans hr.1.le, hr.2.le⟩)) _
  have hzero : M = 0 := by
    by_contra hne
    have hlt := ENNReal.mul_lt_mul_left hne hD.ne hA
    rw [one_mul] at hlt
    exact hlt.not_ge hb
  exact fun t ht => bot_unique ((le_biSup D ht).trans_eq hzero)

/-- If D is the squared distance of two flows and A is locally integrable
on the nonnegative half-line, the zero-initial integral inequality forces
D to vanish at every time. No regularity of D beyond boundedness is used. -/
theorem gronwall_zero
    (hA : ∀ T > 0, (∫⁻ r in Ioo 0 T, A r) < ⊤)
    (hD : ∀ T > 0, (⨆ t ∈ Icc 0 T, D t) < ⊤)
    (hi : ∀ t ≥ 0, D t ≤ ∫⁻ r in Ioo 0 t, A r * D r) :
    ∀ t ≥ 0, D t = 0 := by
  intro t ht
  by_contra hne
  let B := {r : ℝ | 0 ≤ r ∧ D r ≠ 0}
  have hb : B.Nonempty := ⟨t, ht, hne⟩
  have hl : 0 ∈ lowerBounds B := fun _ hr => hr.1
  have hs : 0 ≤ sInf B := le_csInf hb hl
  have hpast : ∀ r ∈ Ioo 0 (sInf B), D r = 0 := by
    intro r hr
    by_contra h
    exact hr.2.not_ge (csInf_le (show BddBelow B from ⟨0, hl⟩) ⟨hr.1.le, h⟩)
  obtain ⟨T, hT, hsmall⟩ := small_interval hs (lt_add_one (sInf B)) (hA _ (by linarith))
  have hvan := vanish_interval hs hT hsmall (hD T (hs.trans_lt hT)) hi hpast
  obtain ⟨r, hr, hrT⟩ := exists_lt_of_csInf_lt hb hT
  exact hr.2 (hvan r ⟨hr.1, hrT.le⟩)

end Finn.EnergyUnique
