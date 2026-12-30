-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.GraphAssemble
public import Finn.GraphInfinity
public import Finn.EnergyVariational

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.GraphApprox


open scoped ContDiff
open Finn.Geometry
variable {B C Ω : Set Plane} {v : Field} {D : Force} {x z : Plane}

/-- Compactification is performed after each inner shift. In particular
its radius need not be uniform over the family of shifted streams. -/
theorem compactify (hk : IsCompact C) (hv : MemLp v 2 volume)
    (hD : MemLp D 2 volume) (h : Fits v D C) :
    ∃ u : ℕ → Field, (∀ n, SmoothTest Cᶜ (u n) ∧ ∀ y, divV (u n) y = 0) ∧
      Tendsto (fun n => eLpNorm (u n - v) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (grad (u n) - D) 2 volume) atTop (𝓝 0) := by
  let δ := fun n => ENNReal.ofReal (size n)
  have hd (n) : 0 < δ n := ENNReal.ofReal_pos.mpr (size_pos n)
  choose w hc hs hz h₁ h₂ using fun n => h _ (hd n)
  have hw (n) : MemLp (w n) 2 volume := by
    have hh := (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr
      ((h₁ n).trans ENNReal.ofReal_lt_top)
    simpa only [sub_add_cancel] using hh.add hv
  have hg (n) : MemLp (grad (w n)) 2 volume := by
    have hh := (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr
      ((h₂ n).trans ENNReal.ofReal_lt_top)
    simpa only [sub_add_cancel] using hh.add hD
  choose f hf hvel hgrad using fun n =>
    GraphInfinity.compact hk (hc n) (hs n) (hz n) (hw n) (hg n)
  choose j hj hj' using fun n => (((hvel n).eventually (gt_mem_nhds (hd n))).and
    ((hgrad n).eventually (gt_mem_nhds (hd n)))).exists
  refine ⟨fun n => f n (j n),fun n => hf n _,?_,?_⟩
  · have hl := (tends hj).add (tends h₁)
    rw [zero_add] at hl
    refine tendsto_const_nhds.squeeze hl (fun _ => zero_le) fun n => ?_
    exact (by simpa only [sub_add_sub_cancel] using
      (eLpNorm_add_le (f := f n (j n) - w n) (g := w n - v) (μ := volume)
        (by norm_num : (1:ℝ≥0∞) ≤ 2)))
  · have hl := (tends hj').add (tends h₂)
    rw [zero_add] at hl
    refine tendsto_const_nhds.squeeze hl (fun _ => zero_le) fun n => ?_
    exact (by simpa only [sub_add_sub_cancel] using
      (eLpNorm_add_le (f := grad (f n (j n)) - grad (w n)) (g := grad (w n) - D)
        (μ := volume) (by norm_num : (1:ℝ≥0∞) ≤ 2)))

private theorem restrict_limit {X : Type} [NormedAddCommGroup X]
    {v : Plane → X} {u : ℕ → Plane → X} (ho : IsOpen Ω)
    (h : Tendsto (fun n => eLpNorm (u n - Ω.indicator v) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n - v) 2 (dx Ω)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze h (fun _ => zero_le) fun n => ?_
  have he : v =ᵐ[dx Ω] Ω.indicator v := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    exact (indicator_of_mem hy _).symm
  rw [eLpNorm_congr_ae ((EventuallyEq.rfl (f := u n)).sub he)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- Simultaneous solenoidal density in the velocity and gradient norms
on every positive rescaling of the smooth exterior. -/
theorem density {K : Set Plane} (hK : Body K) {a : ℝ} (ha : 0 < a) :
    EnergyVariational.GraphDensity (exterior K a) := by
  intro v D hz hs
  have hk : IsCompact (exterior K a)ᶜ := by
    rw [exterior,compl_compl]
    exact hK.2.2.1.image (by fun_prop)
  have ho := hk.isClosed.isOpen_compl
  rw [compl_compl] at ho
  obtain ⟨u,hu,h₁,h₂⟩ := compactify hk
    ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hz.1)
    ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hz.2.1)
    (whole hK ha hz hs)
  rw [compl_compl] at hu
  exact ⟨u,hu,restrict_limit ho h₁,restrict_limit ho h₂⟩

end Finn.GraphApprox
