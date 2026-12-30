-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ReverseFlowIdentify

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ReverseFlow

open EnergyTest

/-! Recover the energy class and the weak equation on the chosen
representative. The time endpoints use slice equality. The integral
on the full product uses joint measurability and the support of the
differentiated test. -/

variable {K Ω : Set Plane} {T : Evolution} {a r t : ℝ}
  {h : Speed} {v u : Flow} {g : Field} {G : Stress}

theorem path_mem (hw : Window K T) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hg : Datum (exterior K a) g) (hr : 0 < r)
    (hsame : Same (exterior K a) (path T a h t g) v)
    (hm : AEStronglyMeasurable (Function.uncurry v) (cylinder (exterior K a) r)) :
    MemLp (Function.uncurry v) 2 (cylinder (exterior K a) r) := by
  have : SFinite (dx (exterior K a)) := by unfold dx; infer_instance
  obtain ⟨C,hC,hb⟩ := Tested.velocity_bound hw hr (by norm_num) (by finiteness)
    ha hh hg.1 hg.2 t
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by finiteness) hm,
    ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  rw [lintegral_prod _ (hm.eNorm.pow_const (2 : ℕ))]
  refine lt_of_le_of_lt (b := ∫⁻ _ in Ioo (0:ℝ) r, C ^ 2) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [Function.uncurry]
    have he := hsame s hs.1.le
    rw [← kinetic_eq (u := v) (s := s) ((path_two hw ha hh t hg hs.1).ae_eq he),
      kinetic, ← eLpNorm_congr_ae he]
    exact pow_le_pow_left₀ bot_le (hb (t-s) (by rw [sub_sub_cancel]; exact ⟨hs.1,hs.2.le⟩)).2 2
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hC) (by simp [Real.volume_Ioo])

theorem load_mem (hh : MeasurableSpeed h) (t : ℝ)
    (hv : MemLp (Function.uncurry v) 2 (cylinder Ω r)) :
    MemLp (Function.uncurry (load h t v)) 2 (cylinder Ω r) := by
  have hm : Measurable (fun p : ℝ × Plane => h (t-p.1)) :=
    hh.1.comp (measurable_const.sub measurable_fst)
  have hd : MemLp (fun p : ℝ × Plane => h (t-p.1) • v p.1 p.2) 2 (cylinder Ω r) := by
    apply hv.of_le (hm.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    refine ae_of_all _ fun p => ?_
    change ‖h (t-p.1) • v p.1 p.2‖ ≤ ‖v p.1 p.2‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh.2 _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hh.2 _).2
  refine memLp_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact hd
  · simp [Function.uncurry,load,Window.column]

theorem product_eq (hu : AEStronglyMeasurable (Function.uncurry u) (cylinder Ω r))
    (hv : AEStronglyMeasurable (Function.uncurry v) (cylinder Ω r))
    (he : ∀ s ∈ Ioo 0 r, u s =ᵐ[dx Ω] v s) :
    Function.uncurry u =ᵐ[cylinder Ω r] Function.uncurry v := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  refine hu.ae_eq_mk.trans (EventuallyEq.trans ?_ hv.ae_eq_mk.symm)
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hu.stronglyMeasurable_mk.measurable hv.stronglyMeasurable_mk.measurable)).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,Measure.ae_ae_of_ae_prod hu.ae_eq_mk,
    Measure.ae_ae_of_ae_prod hv.ae_eq_mk] with s hs hu' hv'
  filter_upwards [hu',hv',he s hs] with y hy hy' hy''
  exact hy.symm.trans (hy''.trans hy')

private theorem trace_congr {w z : Field} {D : Force} (hw : ZeroTrace Ω w D)
    (he : w =ᵐ[dx Ω] z) : ZeroTrace Ω z D := by
  obtain ⟨h₂,hD,f,hf,ht,hg⟩ := hw
  refine ⟨h₂.ae_eq he,hD,f,hf,ht.congr fun n => ?_,hg⟩
  exact eLpNorm_congr_ae ((EventuallyEq.rfl (f := f n)).sub he)

theorem admissible_congr (hu : Admissible Ω r u G)
    (hv : AEStronglyMeasurable (Function.uncurry v) (cylinder Ω r))
    (he : ∀ s ∈ Icc 0 r, u s =ᵐ[dx Ω] v s) : Admissible Ω r v G := by
  refine ⟨hv,?_,hu.grad,?_,?_,?_⟩
  · refine lt_of_le_of_lt (iSup₂_le fun s hs => ?_) hu.bounded
    rw [← eLpNorm_congr_ae (he s hs)]
    exact le_biSup (fun x => eLpNorm (u x) 2 (dx Ω)) hs
  · filter_upwards [hu.trace,ae_restrict_mem measurableSet_Ioo] with s ht hs
    exact trace_congr ht (he s (Ioo_subset_Icc_self hs))
  · intro s hs φ hφ
    refine Eq.trans (integral_congr_ae ?_) (hu.sol s hs φ hφ)
    filter_upwards [he s hs] with y hy
    rw [hy]
  · intro f hf
    refine (hu.weak f hf).congr fun s hs => ?_
    apply integral_congr_ae
    filter_upwards [he s hs] with y hy
    rw [hy]

/-- The stress is built from v. At positive times in the test cylinder
the Stokes solution u equals v. Away from that cylinder the residual
is zero because the time and Laplacian tests vanish. -/
theorem momentum (hu : Forced Ω r 0 u 0 (load h t v))
    (he : Function.uncurry u =ᵐ[cylinder Ω r] Function.uncurry v) :
    Momentum Ω (Ioo 0 r) (reversed h t) v 0 := by
  intro φ hφ
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hp := (MildWeak.smooth_of_test hφ).adj (h := 0) continuous_const
  let k := fun p : ℝ × Plane =>
    inner ℝ (v p.1 p.2) (deriv (fun s => φ s p.2) p.1 + reversed h t p.1 •
      Dx 0 (φ p.1) p.2 + lap (φ p.1) p.2) - pair ((0 : Stress) p.1 p.2) (grad (φ p.1) p.2)
  have eq (p : ℝ × Plane) :
      density 0 u 0 (load h t v) φ p - k p =
        inner ℝ (u p.1 p.2 - v p.1 p.2) (MildWeak.adj 0 φ p.1 p.2) := by
    simp [density,k,load,reversed,Window.column,pair,Fin.sum_univ_two,grad,
      MildWeak.adj,MildWeak.time,inner_add_right,inner_sub_left,real_inner_smul_left,
      real_inner_smul_right]
    ring
  have ha : density 0 u 0 (load h t v) φ =ᵐ[volume.prod (dx Ω)] k := by
    unfold EnergyTest.cylinder at he
    rw [Measure.restrict_prod_eq_prod_univ] at he
    filter_upwards [(ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).mp he] with p h
    rw [← sub_eq_zero,eq]
    by_cases hs : p.1 ∈ Ioo 0 r
    · have hx : u p.1 p.2 = v p.1 p.2 := h ⟨hs,mem_univ _⟩
      rw [hx, sub_self, inner_zero_left]
    · rw [hp.zero hs, Pi.zero_apply, inner_zero_right]
  obtain ⟨hi,hz⟩ := hu φ hφ
  exact ⟨hi.congr ha,(integral_congr_ae ha.symm).trans hz⟩

end Finn.ReverseFlow
