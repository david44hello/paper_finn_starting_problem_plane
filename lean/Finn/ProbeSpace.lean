-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraJointRegular
public import Finn.AnnulusGeometry
public import Finn.AnnulusBuildStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

/-! A dual compactness argument for Lemma 6. The probes are smooth fields
on a fixed band. Their L² pairing tends to zero against each fixed
L² datum. The family of lagged velocities is controlled on a larger band. -/

structure Tests (V : Set Plane) (g : ℕ → Field) (B : ℝ≥0∞) : Prop where
  finite : B < ⊤
  smooth : ∀ n, SmoothTest V (g n)
  bound : ∀ n, eLpNorm (g n) 2 volume ≤ B
  weak : ∀ f : Field, MemLp f 2 volume → Tendsto (fun n => Weak.dot f (g n)) atTop (𝓝 0)

def LocalCompact (V W : Set Plane) : Prop :=
  ∀ {g v : ℕ → Field} {B M : ℝ≥0∞}, Tests V g B → M < ⊤ →
    (∀ᶠ n in atTop, MemLp (v n) 4 volume ∧ eLpNorm (v n) 4 volume ≤ M ∧
      ContDiffOn ℝ 1 (v n) W ∧ ∀ i, eLpNorm (Dx i (v n)) 2 (dx W) ≤ M) →
    Tendsto (fun n => Weak.dot (v n) (g n)) atTop (𝓝 0)

structure Region (K : Set Plane) (Q : ℕ → Trajectory) (V W : Set Plane) : Prop where
  openV : IsOpen V
  compact : IsCompact (closure V)
  sub : V ⊆ W
  openW : IsOpen W
  away : ∀ᶠ n in atTop, W ⊆ exterior K (Q n).a
  localCompact : LocalCompact V W

theorem Tests.reindex (G : Tests V g B) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Tests V (g ∘ σ) B :=
  ⟨G.finite,fun n => G.smooth (σ n),fun n => G.bound (σ n),
    fun f hf => (G.weak f hf).comp hσ⟩

theorem Region.reindex (R : Region K Q V W) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Region K (Q ∘ σ) V W :=
  ⟨R.openV,R.compact,R.sub,R.openW,hσ.eventually R.away,R.localCompact⟩

theorem sequence_sub (hd : Compact.SequenceData K T E Q t) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) : Compact.SequenceData K T E (Q ∘ σ) (t ∘ σ) := by
  obtain ⟨M,hM⟩ := hd.bounded
  exact ⟨fun n => hd.solution (σ n),hd.shrink.comp hσ,⟨M,fun n => hM (σ n)⟩,
    hd.vanish.comp hσ,fun n => hd.times (σ n)⟩

theorem Tests.mem (G : Tests V g B) (n : ℕ) (p : ℝ≥0∞) : MemLp (g n) p volume :=
  (G.smooth n).1.continuous.memLp_of_hasCompactSupport (G.smooth n).2.1

theorem Tests.lower (G : Tests V g B) (hk : IsCompact (closure V))
    {p : ℝ≥0∞} (h₀ : 0 < p) (hp : p ≤ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, eLpNorm (g n) p volume ≤ C := by
  let μ := dx (closure V)
  have hμ : μ univ < ⊤ := by unfold μ dx; rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top
  have hpos := ENNReal.toReal_pos h₀.ne' (hp.trans_lt (by finiteness)).ne
  have hn : 0 ≤ 1/p.toReal - 1/(2:ℝ≥0∞).toReal :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hpos (ENNReal.toReal_mono (by finiteness) hp))
  refine ⟨B * μ univ ^ (1/p.toReal - 1/(2:ℝ≥0∞).toReal),
    ENNReal.mul_lt_top G.finite (ENNReal.rpow_lt_top_of_nonneg hn hμ.ne),fun n => ?_⟩
  have he : (closure V).indicator (g n) = g n :=
    indicator_eq_self.mpr ((subset_tsupport _).trans ((G.smooth n).2.2.trans subset_closure))
  rw [← he,eLpNorm_indicator_eq_eLpNorm_restrict isClosed_closure.measurableSet.nullMeasurableSet]
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp h₀).trans
    (mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (G.bound n)) _)

theorem Region.pair (R : Region K Q V W) (G : Tests V g B) (f : ℕ → Field) :
    ∀ᶠ n in atTop, pairing (exterior K (Q n).a) (f n) (g n) = Weak.dot (f n) (g n) := by
  filter_upwards [R.away] with n hn
  rw [pairing,dx,Weak.dot]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (f := g n)
      (fun hz => hy (hn (R.sub ((G.smooth n).2.2 hz)))), inner_zero_right]

end Finn.Probe
