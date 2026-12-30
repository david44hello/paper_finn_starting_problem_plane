-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusGeometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Annulus

open Finn.Geometry

variable {Ω : Set Plane} {ρ t : ℝ} {M : ℝ≥0∞}

/-- The weak derivative costs only the norm of the differentiated test.
In particular, no bounds on the derivatives of the original velocities
are needed to start the heat estimate. -/
theorem pairing_four {v g : Field} (hv : MemLp v 4 volume) (hg : MemLp g (4/3) volume) :
    ‖pairing univ v g‖ₑ ≤ eLpNorm v 4 volume * eLpNorm g (4/3) volume := by
  have hp : ENNReal.ofReal (4/3 : ℝ) = 4/3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hc : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
  have he : dx univ = volume := by simp [dx]
  have h := Window.pairing_le (Ω := univ) (f := v) (g := g) hc
    (by rw [ENNReal.ofReal_ofNat, he]; exact hv) (by rw [hp, he]; exact hg.eLpNorm_lt_top)
  rwa [ENNReal.ofReal_ofNat,hp,he] at h

theorem curl_bound {v : Field} (hv : MemLp v 4 volume) (hM : eLpNorm v 4 volume ≤ M)
    {φ : Plane → ℝ} (hφ : SmoothTest Ω φ) :
    ‖curlTest v φ‖ₑ ≤ M * eLpNorm (streamVelocity φ) (4/3) volume := by
  have hg := smoothTest_streamVelocity hφ
  exact (pairing_four hv (hg.1.continuous.memLp_of_hasCompactSupport hg.2.1)).trans
    (mul_le_mul_left hM _)

private theorem volume_middle (ρ : ℝ) : dx (middle ρ) univ < ⊤ := by
  rw [dx, Measure.restrict_apply_univ]
  exact lt_of_le_of_lt ((measure_mono (show middle ρ ⊆ disk (9/4) from fun _ hy => hy.2)).trans
    (Compact.volume_disk_le _)) (by finiteness)

private theorem curl_four {C : ℝ≥0∞} (hc : C < ⊤) {w : Plane → ℝ}
    (hw : eLpNorm w ⊤ (dx (middle ρ)) ≤ C) :
    eLpNorm w 4 (dx (middle ρ)) ≤ C * dx (middle ρ) univ ^ (1/4 : ℝ) := by
  have hm := aestronglyMeasurable_of_eLpNorm_lt_top (hw.trans_lt hc)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 4) (q := ⊤) le_top hm
  norm_num at h
  exact h.trans (mul_le_mul_left hw _)

/-- Two interior estimates on nested open sets, followed later by
restriction to the measurable annulus including its inner circle. -/
theorem interior (hh : InteriorHeat) (he : InteriorDivCurl)
    (hρ : 0 < ρ) (hM : M < ⊤) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ (t : ℝ) (U : Flow),
      CurlHeat (outer ρ) (t-ρ/4) t U →
      DivFreeOn (middle ρ) (U t) →
      (∀ r ∈ Ioc (t-ρ/4) t, MemLp (U r) 4 volume ∧ eLpNorm (U r) 4 volume ≤ M) →
      W14 (innerBand ρ) D (U t) := by
  obtain ⟨⟨hm,hmo⟩,⟨hi,him⟩,_⟩ := nested hρ
  obtain ⟨C,hC,hheat⟩ := hh _ _ (open_band _ _) (open_band _ _) hm hmo
    (ρ/4) (by positivity) M hM
  let B := C * dx (middle ρ) univ ^ (1/4 : ℝ)
  have hB : B < ⊤ := ENNReal.mul_lt_top hC
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (volume_middle ρ).ne)
  obtain ⟨D,hD,hell⟩ := he _ _ (open_band _ _) (open_band _ _) hi him
    (M+B) (ENNReal.add_lt_top.mpr ⟨hM,hB⟩)
  refine ⟨D,hD,fun t U hU hd h₄ => ?_⟩
  obtain ⟨w,hw,hbound⟩ := hheat t U hU (fun r hr => (h₄ r hr).1)
    (fun r hr _ hφ => curl_bound (h₄ r hr).1 (h₄ r hr).2 hφ)
  have ht := h₄ t ⟨by linarith,le_rfl⟩
  exact hell _ w hd hw ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (ht.2.trans le_self_add)) ((curl_four hC hbound).trans le_add_self)

end Finn.Annulus
