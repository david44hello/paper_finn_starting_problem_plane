-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.AnnulusBuildDrift
public import Finn.TestedTime
public import Finn.Window

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ReverseFlow

/-! Weak measurability at positive lags, using just the window inputs.
Restart both adjoints at a common intermediate time and move the short
step onto the projected observation. No regularity of the speed beyond
measurability, or trace on the diagonal, is used. -/

open AnnulusBuild (two two_inner restart_close)

variable {K : Set Plane} {T : Evolution} {Q : Window.Projection}
  {a s m t : ℝ} {h : Speed} {f g : Field}

private theorem restart_pair (hw : Window K T) (hd : Window.Duality K T Q)
    (hc : Window.Composition K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hsm : s < m) (hmt : m < t)
    (hf : MemLp f 2 (dx (exterior K a))) (hp : Datum (exterior K a) (Q a f))
    (hg : Datum (exterior K a) g) :
    let Ω := exterior K a
    pairing Ω f (T.adjoint a h t s g) =
      inner ℝ (two Ω (T.forward a h m s (Q a f))) (two Ω (T.adjoint a h t m g)) := by
  let Ω := exterior K a
  let w := T.adjoint a h t m g
  have hm := hc.1 true 2 (by norm_num) a ha h hh (-t) (-m) (neg_lt_neg hmt) g
    ⟨by simpa using hg.1, hg.2⟩
  have he := hm.2.2 (-s) (neg_lt_neg hsm)
  simp only [Window.velocity, Window.flow, ↓reduceIte, neg_neg] at hm he
  have hw₂ : MemLp w 2 (dx Ω) :=
    (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh hmt hg.1 hg.2).2
  have hv := (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh hsm hp.1 hp.2).1
  have hz := (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh hsm hw₂ hm.2.1).2
  have H := (hd a ha h hh (-m) (-s) (neg_lt_neg hsm) 2 le_rfl 2 le_rfl f
    (by norm_num [Real.conjExponent]; exact hf)).1 true w
  simp only [Window.velocity, Window.flow, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, neg_neg, ENNReal.ofReal_ofNat] at H
  have eq := H ⟨hw₂,hm.2.1⟩ (Tested.integrable_inner hz hf)
  dsimp only
  rw [two_inner hv hw₂]
  calc
    _ = pairing Ω (T.adjoint a h m s w) f := by
      apply integral_congr_ae
      filter_upwards [he] with y hy
      rw [hy, real_inner_comm]
    _ = pairing Ω w (T.forward a h m s (Q a f)) := eq
    _ = _ := integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

/-- Right continuity in the initial time for any L² observation. -/
theorem adjoint_right (hw : Window K T) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hg : Datum (exterior K a) g)
    (hf : MemLp f 2 (dx (exterior K a))) :
    ContinuousWithinAt (fun r => pairing (exterior K a) f (T.adjoint a h t r g)) (Ioi s) s := by
  let Ω := exterior K a
  obtain ⟨_,_,hp⟩ := hq 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hp
  obtain ⟨h₂,hsol,_⟩ := hp a ha f hf
  have hv : Datum Ω (Q a f) := ⟨h₂,hsol⟩
  obtain ⟨C,hC,hb⟩ := Tested.velocity_bound hw (sub_pos.mpr hst)
    (by norm_num) (by finiteness) ha hh hg.1 hg.2 t
  have hlim := (restart_close hw hs hq hc hd hwg hF ha hh hf hv s).mul_const C.toReal
  rw [zero_mul] at hlim
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show s < (s+t)/2 by linarith))] with r hr hr'
  change s < r at hr
  let x := r+(r-s)
  have hrx : r < x := by unfold x; linarith
  have hxt : x < t := by unfold x; linarith
  let w := T.adjoint a h t x g
  have hw₂ : MemLp w 2 (dx Ω) :=
    (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh hxt hg.1 hg.2).2
  have hn : ‖two Ω w‖ ≤ C.toReal := by
    rw [two, dite_eq_left hw₂, Lp.norm_toLp]
    exact ENNReal.toReal_mono hC.ne (hb x ⟨sub_pos.mpr hxt,sub_le_sub_left (hr.trans hrx).le _⟩).2
  rw [restart_pair hw hd hc ha hh hrx hxt hf hv hg,
    restart_pair hw hd hc ha hh (hr.trans hrx) hxt hf hv hg,
    dist_eq_norm, ← inner_sub_left, dist_eq_norm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

theorem measurable_row (hw : Window K T) (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (t : ℝ) (hg : Datum (exterior K a) g)
    (hf : MemLp f 2 (dx (exterior K a))) :
    Measurable ((Iio t).indicator (fun r => pairing (exterior K a) f (T.adjoint a h t r g))) := by
  apply IsRightContinuous.measurable
  intro s
  unfold ContinuousWithinAt
  by_cases hst : s < t
  · rw [indicator_of_mem (mem_Iio.mpr hst)]
    refine (adjoint_right hw hs hq hc hd hwg hF ha hh hst hg hf).tendsto.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hst)] with r hr
    simp only [indicator_of_mem (mem_Iio.mpr hr)]
  · rw [indicator_of_notMem (show s ∉ Iio t from hst)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (indicator_of_notMem (show r ∉ Iio t from fun h => hst (lt_trans hr h)) _).symm

/-- The additional measurability input to the tested identity follows
already from the inputs of Lemma 2. -/
theorem adjointMeasurable (hs : Window.Stokes K T)
    (hq : Window.Helmholtz K Q) (hc : Window.Composition K T)
    (hd : Window.Duality K T Q) (hwg : Window.WeightedGradient K T)
    (hF : Window.Formulas K T Q) : Tested.AdjointMeasurable K T := by
  intro a ha h hh t g hg hdiv f hf
  have hw := Window.window_of_stokes hs hq hc hd hwg hF
  have hm := measurable_row hw hs hq hc hd hwg hF ha hh t (Geometry.datum_of_smoothTest hg hdiv) hf
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr
  exact indicator_of_mem hr _

end Finn.ReverseFlow
