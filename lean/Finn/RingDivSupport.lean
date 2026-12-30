-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RingDivTransfer

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RingDiv

open Vorticity FarSource
variable {f : Scalar} {q : ℝ≥0∞}

private theorem compact_radii (hs : tsupport f ⊆ annulus) :
    ∃ a b, 1 < a ∧ b < (3/2:ℝ) ∧ ∀ x ∈ tsupport f, radius x ∈ Icc a b := by
  have h : IsCompact (tsupport f) := (Geometry.isCompact_closedDisk (3/2)).of_isClosed_subset
    (isClosed_tsupport f) fun _ hx => (hs hx).2.le
  rcases (tsupport f).eq_empty_or_nonempty with he|hne
  · exact ⟨5/4,5/4,by norm_num,by norm_num,by simp [he]⟩
  obtain ⟨x,hx,hmin⟩ := h.exists_isMinOn hne continuous_radius.continuousOn
  obtain ⟨y,hy,hmax⟩ := h.exists_isMaxOn hne continuous_radius.continuousOn
  exact ⟨radius x,radius y,(hs hx).1,(hs hy).2,fun _ hz => ⟨hmin hz,hmax hz⟩⟩

private theorem total_avg (hs : tsupport f ⊆ annulus) (hz : ZeroIntegral f) :
    (∫ r in radii, avg (load f) r) = 0 := by
  have hm := load_mem (q := 1) one_pos (memLp_one_iff_integrable.mpr hz.1)
  have he := (integral_prod (load f) (memLp_one_iff_integrable.mp hm)).symm
  rw [load_integral hs,hz.2] at he
  simp only [avg,integral_const_mul,he,mul_zero]

/-- The annular field vanishes outside the closed radial range of the
support of f. The zero total mass is used exactly at the outer edge. -/
theorem support (hs : tsupport f ⊆ annulus) (hz : ZeroIntegral f) :
    tsupport (solve f) ⊆ annulus := by
  obtain ⟨a,b,ha,hb,hf⟩ := compact_radii hs
  have off {r : ℝ} (hr : r ∈ radii) (h : r ∉ Icc a b) (θ : ℝ) :
      load f (r,θ) = 0 := by
    have hn : polarCoord.symm (r,θ) ∉ tsupport f := by
      intro hc
      have he : radius (polarCoord.symm (r,θ)) = r := by
        change Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r
        rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,
          Real.sqrt_sq (zero_le_one.trans hr.1.le)]
      exact h (he ▸ hf _ hc)
    rw [load, image_eq_zero_of_notMem_tsupport hn,mul_zero]
  have avg_off {r : ℝ} (hr : r ∈ radii) (h : r ∉ Icc a b) : avg (load f) r = 0 := by
    simp only [avg,off hr h,integral_zero,mul_zero]
  have radial_off {r : ℝ} (hr : r ∈ radii) (h : r ∉ Icc a b) : radial (load f) r = 0 := by
    rcases not_and_or.mp h with h₁|h₂
    · apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      exact avg_off ⟨hu.1,hu.2.trans hr.2⟩ (fun h => h₁ (h.1.trans hu.2.le))
    · rw [radial, ← total_avg hs hz]
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator
        (show MeasurableSet radii from measurableSet_Ioo)]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      by_cases hu : u ∈ Ioo 1 r
      · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ radii from ⟨hu.1,hu.2.trans hr.2⟩)]
      · rw [indicator_of_notMem hu]
        by_cases hu' : u ∈ radii
        · rw [indicator_of_mem hu',avg_off hu' (fun hi => hu ⟨hu'.1,hi.2.trans_lt (lt_of_not_ge h₂)⟩)]
        · rw [indicator_of_notMem hu']
  refine subset_trans (b := radius ⁻¹' Icc a b)
    (closure_minimal ?_ (isClosed_Icc.preimage continuous_radius)) ?_
  · intro x hx
    by_contra hn
    apply hx
    by_cases hx : x ∈ annulus ∩ polarCoord.source
    · have hr : (polarCoord x).1 ∈ radii := hx.1
      have h : (polarCoord x).1 ∉ Icc a b := hn
      rw [solve,indicator_of_mem hx]
      simp only [vector,radial_off hr h,angular,off hr h,avg_off hr h]
      simp
    · exact indicator_of_notMem hx _
  · exact fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩

end Finn.RingDiv
