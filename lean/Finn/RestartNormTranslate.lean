-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestartNormLift
public import Finn.EnergyUniqueDifference
public import Finn.TranslateLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestartNorm

/-! The same linear representation yields the late unit-drive formula
needed for time translation, with the original spatial representatives. -/

variable {K Ω : Set Plane} {T : Evolution} {h : Speed} {v : Flow} {E : Field} {t : ℝ}

theorem lift_admissible (hE : Lift E) (hh : Start h) (hv : WeakSolution Ω E h 0 v)
    (ht : 0 < t) :
    ∃ G, EnergyTest.Admissible Ω t (fun r => v r + h r • E) G := by
  obtain ⟨hm,hb,G,hG,htr⟩ := hv.2.2.2.1 t ht
  refine ⟨G,hm,hb,hG,htr,fun r hr => hv.2.2.1 r hr.1,?_⟩
  intro g hg
  have hE₂ : MemLp E 2 (dx Ω) := (Tested.lift_memLp hE).restrict _
  have hc : ContinuousOn (fun r => h r * pairing Ω E g) (Icc 0 t) :=
    hh.1.continuousOn.mul continuousOn_const
  refine (((hv.1.2 g hg).mono Icc_subset_Ici_self).add hc).congr ?_
  intro r hr
  change pairing Ω (v r + h r • E) g = pairing Ω (v r) g + h r * pairing Ω E g
  rw [Tested.pairing_add (Tested.integrable_inner (hv.1.1 r hr.1) hg)
    (Tested.integrable_inner (hE₂.const_smul (h r)) hg)]
  simp only [pairing, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

theorem stress_two (hΩ : MeasurableSet Ω) (hE : Lift E) (hh : Start h)
    (hv : WeakSolution Ω E h 0 v) (ht : 0 < t) :
    MemLp (Function.uncurry (negativeProduct v v)) 2 (EnergyTest.cylinder Ω t) := by
  have := EnergyUnique.four_four
  have h4 := EnergyUnique.solution_memLp_four hΩ hE hh hv ht
  exact memLp_pi_iff.mpr fun i => ((h4.eval_piLp i).smul (r := 2) h4).neg

/-- A single late-time identity on an arbitrary finite interval. -/
theorem translate_formula (hK : Body K) (hm : LinearMild K T) (hE : Lift E)
    {a s : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : Start h)
    (hv : WeakSolution (exterior K a) E h 0 v)
    (hs : 1 ≤ s) (hst : s < t) {φ : Field} (hφ : SmoothTest (exterior K a) φ) :
    TranslateLimit.Formula (exterior K a) T a E v s t φ := by
  let Ω := exterior K a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have ht : 0 < t := (zero_lt_one.trans_le hs).trans hst
  have hspeed : MeasurableSpeed unitDrive :=
    ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨G,hG⟩ := lift_admissible hE hh hv ht
  have hb : MemLp (Dx 0 E - lap E) 2 (dx Ω) :=
    ((Tested.dx_memLp hE).sub (Tested.lap_memLp hE)).restrict _
  have hF := stress_two (Tested.measurable_exterior hK a) hE hh hv ht
  have he := hm a ha unitDrive hspeed s t (zero_le_one.trans hs) hst
    (fun r => v r + h r • E) (fun _ => Dx 0 E - lap E) (negativeProduct v v) G hG
    (hb.comp_snd (volume.restrict (Ioo 0 t))) hF (lifted_forcing hE hh hv hs hst) φ hφ
  simpa only [TranslateLimit.Formula, TranslateLimit.sourceTest, negativeProduct,
    hh.2.2.2 s hs, hh.2.2.2 t (hs.trans hst.le), one_smul] using he

/-- The shared energy-class input proves LateMild. Neither a second
representative nor a bound on the wake norm is needed. -/
theorem lateMild_of_linear (hK : Body K) (hm : LinearMild K T) (hE : Lift E) :
    TranslateLimit.LateMild K T E := by
  intro a ha h hh v hv _
  refine ⟨v,fun _ _ => EventuallyEq.rfl,(TranslateLimit.duhamel_iff _).mpr ?_⟩
  intro s hs t _ hst φ hφ
  exact translate_formula hK hm hE ha hh hv ((by norm_num : (1:ℝ) ≤ 3).trans hs) hst hφ

end Finn.RestartNorm
