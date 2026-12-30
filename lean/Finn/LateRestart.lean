-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestartNormProof
public import Finn.RestartControl
public import Finn.EnergyUnique
public import Finn.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.LateRestart

/-- The remaining statement is qualitative. For the short-window argument
we require the tested variation-of-constants formula and local L⁴
continuity beginning at some finite time, with no uniform L⁴ bound. -/
def Input (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ E, Lift E → ∀ h, Start h →
    ∀ U, Steady (exterior K a) U → ∀ v, WeakSolution (exterior K a) E h 0 v →
    UniformLimit (exterior K a) v U →
    ∀ f, Datum (exterior K a) f → ∀ u, WeakSolution (exterior K a) E h f u →
      RestartIteration.Regular (exterior K a) (u-v) ∧ RestartNorm.Mild K T a h v (u-v)

theorem steady_bound {K : Set Plane} (hK : Body K) {a : ℝ} {U : Field}
    (hU : Steady (exterior K a) U) : ∃ M : ℝ, eLpNorm U ⊤ (dx (exterior K a)) ≤ ENNReal.ofReal M := by
  have hg := hU.2.2.2.1.eventually (Metric.ball_mem_nhds (0:Vec) zero_lt_one)
  obtain ⟨s,hs,hsub⟩ := hg
  obtain ⟨R,hR⟩ := mem_atTop_sets.mp hs
  let Ω := exterior K a
  have hcompact : IsCompact (Geometry.closedDisk R ∩ closure Ω) :=
    (Geometry.isCompact_closedDisk R).inter_right isClosed_closure
  obtain ⟨B,hB⟩ := hcompact.exists_bound_of_continuousOn (hU.2.1.mono inter_subset_right)
  have hm : MeasurableSet Ω :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).measurableSet.compl
  have hu : AEStronglyMeasurable U (dx Ω) :=
    (hU.2.1.mono subset_closure).aestronglyMeasurable hm
  refine ⟨max 1 B, ?_⟩
  rw [eLpNorm_exponent_top hu]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem (μ := volume) hm] with y hy
  rcases le_total (radius y) R with h|h
  · exact (hB y ⟨h,subset_closure hy⟩).trans (le_max_right _ _)
  · have hb : U y ∈ Metric.ball (0 : Vec) 1 := hsub (show y ∈ radius ⁻¹' s from hR _ h)
    exact le_max_of_le_left (by simpa using (Metric.mem_ball.mp hb).le)

theorem late_bound {K : Set Plane} (hK : Body K) {a : ℝ} {U : Field} {v : Flow}
    (hU : Steady (exterior K a) U) (hlim : UniformLimit (exterior K a) v U) :
    ∃ B : ℝ, ∀ᶠ t in atTop, eLpNorm (v t) ⊤ (dx (exterior K a)) ≤ ENNReal.ofReal B := by
  obtain ⟨M,hM⟩ := steady_bound hK hU
  refine ⟨1+max 0 M, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim 1 zero_lt_one] with t ht
  have hb := add_le_add ht (hM.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 M)))
  rw [ENNReal.ofReal_add zero_le_one (le_max_left _ _), ENNReal.ofReal_one]
  convert (eLpNorm_add_le (by simp : (1:ℝ≥0∞) ≤ ⊤)).trans hb using 2
  rw [sub_add_cancel]

theorem localRestart {K : Set Plane} {T : Evolution} (hK : Body K) (hw : Window K T)
    (hr : Input K T) : PerturbationApply.LocalRestart K := by
  intro a ha E hE h hh U hU v hv hlim f hf u hu
  obtain ⟨hreg,hm⟩ := hr a ha E hE h hh U hU v hv hlim f hf u hu
  have hs : ∀ t ≥ 0, Solenoidal (exterior K a) ((u-v) t) := by
    intro t ht
    have hΩ : MeasurableSet (exterior K a) :=
      (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).measurableSet.compl
    have hp := EnergyUnique.two_data_valid hΩ ha hE hh hu hv hf (by linarith : 0 < t+1)
    exact hp.2.2.2.2.2.2.2.1 t ⟨ht,by linarith⟩
  have hspeed : MeasurableSpeed h := ⟨hh.1.measurable, ShiftDrift.start_range hh⟩
  exact RestartIteration.restart (RestartNorm.estimates hK.2.2.1 hw ha hspeed
    (late_bound hK hU hlim) (EnergyUnique.continuous_sub hu.1 hv.1) hs hm) hreg

end Finn.LateRestart
