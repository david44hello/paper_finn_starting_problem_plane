-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Continuation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation.Local

variable {Ω : Set Plane} {s t b : ℝ} {x y v : Flow} {R : Flow → Flow}

/-! Continuity of the space-time L⁴ norm on a moving time interval.
Its fourth power is the primitive of a nonnegative scalar function,
even for a field defined only up to null sets in space-time. -/

def size (Ω : Set Plane) (s t : ℝ) (x : Flow) : ℝ := (N Ω s t x).toReal

theorem nonneg : 0 ≤ size Ω s t x := ENNReal.toReal_nonneg

theorem measure_mono (hs : 0 ≤ s) (ht : t ≤ b) : slab Ω s t ≤ slab Ω 0 b := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact Measure.prod_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo hs ht)) le_rfl

theorem mem (hx : Loc Ω x) (hs : 0 ≤ s) (t : ℝ) :
    MemLp (Function.uncurry x) 4 (slab Ω s t) :=
  (hx (max t 1) (zero_lt_one.trans_le (le_max_right _ _))).mono_measure
    (measure_mono hs (le_max_left _ _))

theorem finite (hx : Loc Ω x) (hs : 0 ≤ s) (t : ℝ) : N Ω s t x < ⊤ :=
  (mem hx hs t).eLpNorm_lt_top

theorem sub (hx : Loc Ω x) (hy : Loc Ω y) : Loc Ω (x-y) :=
  fun t ht => (hx t ht).sub (hy t ht)

theorem zero_iff (hx : Loc Ω x) (hy : Loc Ω y) (t : ℝ) :
    size Ω 0 t (x-y) = 0 ↔ EqTo Ω t x y := by
  rw [size, ENNReal.toReal_eq_zero_iff, or_iff_left (finite (sub hx hy) le_rfl t).ne,
    N, eLpNorm_eq_zero_iff (by norm_num)]
  exact ⟨fun h => h.mono fun _ h => sub_eq_zero.mp h, fun h =>
    h.mono fun _ h => sub_eq_zero.mpr h⟩

theorem size_mono (hx : Loc Ω x) (hs : 0 ≤ s) (ht : t ≤ b) :
    size Ω s t x ≤ size Ω 0 b x :=
  ENNReal.toReal_mono (finite hx le_rfl b).ne (eLpNorm_mono_measure _ (measure_mono hs ht))

theorem continuous_size (hx : Loc Ω x) (hs : 0 ≤ s) :
    ContinuousOn (fun t => size Ω s t x ^ 4) (Ici 0) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let F := fun u => ∫⁻ y, ‖x u y‖ₑ ^ 4 ∂dx Ω
  let G := (Ioi s).indicator F
  have he (t : ℝ) : N Ω s t x ^ 4 = ∫⁻ u in Ioo 0 t, G u := by
    have h : Ioi s ∩ Ioo 0 t = Ioo s t := by
      ext u
      simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
      constructor
      · exact fun p => ⟨p.1,p.2.2⟩
      · exact fun p => ⟨p.1,hs.trans_lt p.1,p.2⟩
    dsimp only [G]
    rw [N,EnergyUnique.norm_four_pow (mem hx hs t).aestronglyMeasurable,
      lintegral_prod _ ((mem hx hs t).aestronglyMeasurable.eNorm.pow_const (4:ℕ)),
      lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,h]
    rfl
  have hc : ContinuousOn (fun t => (∫⁻ u in Ioo 0 t, G u).toReal) (Ici 0) := by
    apply DirContinuity.primitive_continuous
    · intro T hT
      exact ((hx T hT).aestronglyMeasurable.eNorm.pow_const (4:ℕ)).lintegral_prod_right'.indicator
        measurableSet_Ioi
    · intro T _
      rw [← he]
      exact ENNReal.pow_lt_top (finite hx hs T)
  simpa only [← he, ENNReal.toReal_pow,size] using hc

theorem small (hx : Loc Ω x) (hs : 0 ≤ s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] s, size Ω s t x < ε := by
  have ht := (continuous_size hx hs s hs).mono
    (show Ioi s ⊆ Ici (0:ℝ) from fun _ h => hs.trans (le_of_lt h))
  have hz : size Ω s s x = 0 := by simp [size,N,slab]
  have he' := ht.eventually (gt_mem_nhds (show size Ω s s x ^ 4 < ε ^ 4 by
    rw [hz,zero_pow (by decide : (4:ℕ) ≠ 0)]; positivity))
  filter_upwards [he'] with t h
  exact lt_of_not_ge fun hh => (not_le_of_gt h) (pow_le_pow_left₀ he.le hh 4)

end Finn.Continuation.Local
