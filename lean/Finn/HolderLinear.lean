-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderBounds
public import Finn.RestartNormTranslate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! Put the unit drift into the stress. The weak-to-mild input is exactly
the linear energy-class theorem used for restart. -/

variable {K Ω : Set Plane} {T : Evolution} {a t : ℝ} {E : Field} {v : Flow} {h : Speed}

private theorem admissible (hE : Lift E) (hh : Start h) (hv : WeakSolution Ω E h 0 v)
    (ht : 0 < t) :
    ∃ J, EnergyTest.Admissible Ω t (fun r => v r + h r • E) J := by
  obtain ⟨hm,hb,J,hJ,htr⟩ := hv.2.2.2.1 t ht
  refine ⟨J,hm,hb,hJ,htr,fun r hr => hv.2.2.1 r hr.1,?_⟩
  intro g hg
  have hc : ContinuousOn (fun r => h r * pairing Ω E g) (Icc 0 t) :=
    hh.1.continuousOn.mul continuousOn_const
  refine (((hv.1.2 g hg).mono Icc_subset_Ici_self).add hc).congr ?_
  intro r hr
  change pairing Ω (v r + h r • E) g = pairing Ω (v r) g + h r * pairing Ω E g
  rw [Finn.Tested.pairing_add (Finn.Tested.integrable_inner (hv.1.1 r hr.1) hg)
    (Finn.Tested.integrable_inner ((lift_mem Ω hE 2).const_smul (h r)) hg)]
  simp only [pairing,Pi.smul_apply,real_inner_smul_left,integral_const_mul]

private theorem energy_two {z : Flow} {J : Stress} (hz : EnergyTest.Admissible Ω t z J) :
    MemLp (Function.uncurry z) 2 (EnergyTest.cylinder Ω t) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by finiteness) hz.meas,
    ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  rw [lintegral_prod _ (hz.meas.eNorm.pow_const (2 : ℕ))]
  let B := ⨆ r ∈ Icc (0:ℝ) t, EnergyTest.kinetic Ω z r
  refine (lintegral_mono_ae (g := fun _ => B) ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' := Ioo_subset_Icc_self hr
    exact (EnergyTest.kinetic_eq (hz.mem hr')).symm.le.trans
      (le_biSup (EnergyTest.kinetic Ω z) hr')
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hz.sup_lt (measure_lt_top _ _)

/-- At the weak level the column z in the drift tensor is the energy
field with the actual time-dependent lift. This avoids imposing a trace
condition on v + E before the start has finished. -/
private def flux (v z : Flow) : Stress :=
  fun r => -tensor (v r) (v r) - tensor (z r) (fun _ => e₁)

private theorem flux_two {z : Flow} {J : Stress} (hΩ : MeasurableSet Ω)
    (hE : Lift E) (hh : Start h) (hv : WeakSolution Ω E h 0 v) (ht : 0 < t)
    (hz : EnergyTest.Admissible Ω t z J) :
    MemLp (Function.uncurry (flux v z)) 2 (EnergyTest.cylinder Ω t) := by
  have := EnergyUnique.four_four
  have h4 := EnergyUnique.solution_memLp_four hΩ hE hh hv ht
  have h2 := energy_two hz
  exact memLp_pi_iff.mpr fun i =>
    ((h4.eval_piLp i).smul (r := 2) h4).neg.sub (h2.const_smul (e₁ i))

private theorem horizontal (z : Flow) (v φ : Flow) (b : Flow) :
    EnergyTest.density 0 z b (flux v z) φ =
      EnergyTest.density unitDrive z b (negativeProduct v v) φ := by
  funext p
  simp only [EnergyTest.density,flux,negativeProduct,Pi.zero_apply,zero_smul,add_zero,
    pair,Pi.sub_apply,inner_sub_left,Finset.sum_sub_distrib,grad,tensor,
    show unitDrive p.1 = 1 from rfl,one_smul,inner_add_right,Fin.sum_univ_two]
  simp [e₁]
  ring

/-- Stokes variation of constants with G = -v ⊗ v - (v+E) ⊗ e₁,
including the time integrability of every test. No bound on X is needed. -/
theorem stokes_of_linear (hK : Body K) (hl : RestartNorm.LinearMild K T) (hE : Lift E)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : Start h) (hv : WeakSolution (exterior K a) E h 0 v) :
    StokesMild (exterior K a) T a E v := by
  intro s hs t hst g hg
  have hlt := sub_pos.mp hst.1
  have ht := (zero_lt_one.trans_le hs).trans hlt
  let Ω := exterior K a
  let z : Flow := fun r => v r + h r • E
  let b : Flow := fun _ => Dx 0 E - lap E
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h0 : MeasurableSpeed 0 := ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨J,hJ⟩ := admissible hE hh hv ht
  have hb : MemLp (Function.uncurry b) 2 (EnergyTest.cylinder Ω t) :=
    (Difference.lift_source_memLp (Ω := Ω) hE 2).comp_snd (volume.restrict (Ioo 0 t))
  have hF := flux_two (Finn.Tested.measurable_exterior hK a) hE hh hv ht hJ
  have he := hl a ha 0 h0 s t (zero_le_one.trans hs) hlt z b (flux v z) J hJ hb hF
    (fun φ hφ => by
      rw [horizontal]
      exact RestartNorm.lifted_forcing hE hh hv hs hlt φ hφ) g hg
  let f := fun r => pairing Ω (source T a 0 E (flux v z) t r) g
  let k := fun r => pairing Ω (source T a 0 E (fun r => G E (v r)) t r) g
  have hz (r : ℝ) (hr : 1 ≤ r) : z r = v r + E := by simp only [z,hh.2.2.2 r hr,one_smul]
  have hf : EqOn f k (Ioo s t) := by
    intro r hr
    simp only [f,k,source,flux,G,hz r (hs.trans hr.1.le)]
  have hi : IntegrableOn f (Ioo s t) := he.1
  have heq : pairing Ω (z t) g = pairing Ω (T.forward a 0 t s (z s)) g +
      ∫ r in Ioo s t, f r := he.2
  rw [hz t (hs.trans hlt.le),hz s hs,setIntegral_congr_fun measurableSet_Ioo hf] at heq
  exact ⟨hi.congr_fun hf measurableSet_Ioo,heq⟩

end Finn.Holder
