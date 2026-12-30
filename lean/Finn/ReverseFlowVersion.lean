-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ReverseFlowTrace
public import Finn.ReverseFlowIdentify

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ReverseFlow

open Metric TopologicalSpace EnergyTest

/-! A measurable version with the same L² class at *every* lag.
A countable family of balls suffices, by differentiation with moving
centers. This avoids a representative hypothesis for norm estimates. -/

variable {Ω K : Set Plane} {T : Evolution} {Q : Window.Projection}
  {a t : ℝ} {h : Speed} {g : Field}

def rad (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem near (n : ℕ) (x : Plane) : ∃ j, dist x (denseSeq Plane j) < rad n :=
  (denseRange_denseSeq Plane).exists_dist_lt x (by unfold rad; positivity)

def idx (n : ℕ) (x : Plane) := Nat.find (near n x)

private theorem idx_meas (n : ℕ) : Measurable (idx n) :=
  measurable_find (near n) (fun _ => isOpen_lt (continuous_id.dist continuous_const)
    continuous_const |>.measurableSet)

def balls (n j : ℕ) := closedBall (denseSeq Plane j) (rad n)

def mean (Ω : Set Plane) (f : Field) (n j : ℕ) : Vec :=
  ⨍ y in balls n j, Ω.indicator f y

def version (Ω : Set Plane) (f : Field) : Field := fun x =>
  WithLp.toLp 2 fun i => limsup (fun n => mean Ω f n (idx n x) i) atTop

theorem version_ae (ho : MeasurableSet Ω) (hf : MemLp g 2 (dx Ω)) :
    version Ω g =ᵐ[dx Ω] g := by
  have h : MemLp (Ω.indicator g) 2 volume := (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hf
  have ha := IsUnifLocDoublingMeasure.ae_tendsto_average volume (h.locallyIntegrable (by norm_num)) 1
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem ho] with x hx hΩ
  have ht : Tendsto rad atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => show 0 < rad n by
      unfold rad; positivity⟩
  have H : Tendsto (fun n => mean Ω g n (idx n x)) atTop (𝓝 (Ω.indicator g x)) := by
    refine hx (fun n => denseSeq Plane (idx n x)) rad ht (Eventually.of_forall fun n => ?_)
    rw [one_mul, mem_closedBall]
    exact (Nat.find_spec (near n x)).le
  rw [indicator_of_mem hΩ] at H
  ext i
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).continuousAt.tendsto.comp H).limsup_eq

private theorem mean_meas (ho : MeasurableSet Ω) {v : Flow}
    (hv : ∀ s, MemLp (v s) 2 (dx Ω))
    (hm : ∀ f : Field, MemLp f 2 (dx Ω) → Measurable (fun s => pairing Ω f (v s)))
    (n j : ℕ) (i : Fin 2) : Measurable (fun s => mean Ω (v s) n j i) := by
  let b : Vec := EuclideanSpace.single i 1
  let B := balls n j
  have hB : MeasurableSet B := measurableSet_closedBall
  have hfin : volume B < ⊤ := measure_closedBall_lt_top
  have hb : MemLp (B.indicator (fun _ => b)) 2 (dx Ω) :=
    (memLp_indicator_const (μ := volume) 2 hB.nullMeasurableSet b (.inr hfin.ne)).restrict _
  have eq (s : ℝ) : mean Ω (v s) n j i =
      (volume.real B)⁻¹ * pairing Ω (B.indicator (fun _ => b)) (v s) := by
    have hf : MemLp (Ω.indicator (v s)) 2 volume :=
      (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr (hv s)
    have hi : IntegrableOn (Ω.indicator (v s)) B volume :=
      (hf.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall _ _)
    have he (c : Vec) : inner ℝ b c = c i := by simp [b,EuclideanSpace.inner_single_left]
    rw [← he,mean,setAverage_eq,real_inner_smul_right,← integral_inner hi]
    congr 1
    rw [← integral_indicator hB,pairing,dx,← integral_indicator ho]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ B <;> by_cases hy : x ∈ Ω <;> simp [hx,hy]
  simp_rw [eq]
  exact measurable_const.mul (hm _ hb)

private theorem choose_meas {f : ℕ → ℝ → ℝ} (hf : ∀ j, Measurable (f j))
    {k : Plane → ℕ} (hk : Measurable k) :
    Measurable (fun p : ℝ × Plane => f (k p.2) p.1) := by
  have h : Measurable (fun p : ℝ × ℕ => f p.2 p.1) :=
    measurable_from_prod_countable_left hf
  exact h.comp (measurable_fst.prodMk (hk.comp measurable_snd))

private theorem seq_meas (ho : MeasurableSet Ω) {v : Flow}
    (hv : ∀ s, MemLp (v s) 2 (dx Ω))
    (hm : ∀ f : Field, MemLp f 2 (dx Ω) → Measurable (fun s => pairing Ω f (v s)))
    (i : Fin 2) (n : ℕ) :
    Measurable (fun p : ℝ × Plane => mean Ω (v p.1) n (idx n p.2) i) := by
  exact choose_meas (f := fun j s => mean Ω (v s) n j i)
    (fun j => mean_meas ho hv hm n j i) (idx_meas n)

theorem version_meas (ho : MeasurableSet Ω) {v : Flow}
    (hv : ∀ s, MemLp (v s) 2 (dx Ω))
    (hm : ∀ f : Field, MemLp f 2 (dx Ω) → Measurable (fun s => pairing Ω f (v s))) :
    Measurable (fun p : ℝ × Plane => version Ω (v p.1) p.2) := by
  have H (i : Fin 2) := Measurable.limsup (seq_meas ho hv hm i)
  have he : Measurable (fun p : ℝ × Plane => fun i => version Ω (v p.1) p.2 i) :=
    Measurable.of_eval H
  exact (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp he

end Finn.ReverseFlow
