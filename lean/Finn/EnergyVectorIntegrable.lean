-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyVectorLaw
public import Finn.FarSourceJoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.EnergyVector
open Vorticity FarSource Extension
open Finn.Representation (Kernels Integrates distance)

/-! Absolute convergence at fixed observation time and far point. Squaring
the separated kernel doubles its order, so the time estimate with arbitrary
order gives a Cauchy–Schwarz bound even before integrating in t. -/

variable {K : Set Plane} {P : EnergyData} {c : Coefficients} {J : Kernels}
  {S A : ℝ≥0∞} {h : Speed} {b : ℝ → Scalar} {k : Flow} {t T : ℝ} {y : Plane}

private theorem annular_sq (j : ℕ) (y : Plane) (τ : ℝ) :
    annular j y τ ^ (2 : ℝ) = annular (2+2*j) y τ := by
  unfold annular
  simp only [ENNReal.iSup_rpow_of_pos (by norm_num : (0:ℝ) < 2)]
  refine iSup_congr fun z => iSup_congr fun _ => ?_
  have hn : 0 ≤ bracket (y-z) τ := by unfold bracket radius; positivity
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), inv_pow, ← pow_mul,
    show (2+j)*2 = 2+(2+2*j) by omega]

theorem causal_lt_top (j : ℕ) (hp : P.Valid K) (hy : 2 ≤ radius y) (t : ℝ) :
    causal (annular j y) (profile K P) t < ⊤ := by
  have hg : AEMeasurable (profile K P) volume :=
    (measurable_annulusNorm hp).add (measurable_forceNorm hp)
  have hs : Split.size K P < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Disc.localMass_lt_top hp.2.2.2.2.2.1).ne,
      ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (Disc.inputMass_lt_top hp.2.2.2.1.1 hp.2.2.2.2.1).ne⟩
  have hr := (volume.measurePreserving_sub_left t).quasiMeasurePreserving
  have hm : AEMeasurable (fun τ => profile K P (t-τ)) volume :=
    hg.comp_quasiMeasurePreserving hr
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi 0))
    Real.HolderConjugate.two_two (measurable_annular j y).aemeasurable hm.restrict).trans_lt
    (ENNReal.mul_lt_top ?_ ?_)
  · simp_rw [annular_sq]
    apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    exact ((TimeKernel.lintegral_iSup_bracket_le (2+2*j) (by linarith : 0 < radius y)
      (by norm_num : (0:ℝ) ≤ 2)).trans_lt ENNReal.ofReal_lt_top).ne
  simp_rw [ENNReal.rpow_two]
  refine lt_of_le_of_lt (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
    (by norm_num)) ?_
  rw [lintegral_sub_left_eq_self (fun s => profile K P s ^ 2) t]
  exact (profile_le hp).trans_lt hs

theorem history_lt_top (j : ℕ) (hp : P.Valid K) (hS : S < ⊤)
    (ht : t ∈ Ioo 0 P.T) (hy : 2 ≤ radius y)
    (hb : ∀ᵐ s : ℝ, s ∈ Ioo 0 P.T → Bound 2 (b s) (S * profile K P s)) :
    EnergyPoint.history P.h t (2+j) b y < ⊤ :=
  (EnergyPoint.history_le j hp ht hy hb).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (factor_lt le_rfl one_le_two (by norm_num)) hS))
        (causal_lt_top j hp hy t))

theorem measurable_distance (hh : Start h) : Measurable (Function.uncurry (distance h)) := by
  have hm : Measurable (ShiftDrift.primitive h) :=
    (intervalIntegral.continuous_primitive hh.1.intervalIntegrable 0).measurable
  change Measurable (fun p : ℝ × ℝ => ∫ s in p.1-p.2..p.1, h s)
  simp_rw [← ShiftDrift.primitive_sub hh.1.measurable (ShiftDrift.start_range hh)]
  exact (hm.comp measurable_fst).sub (hm.comp (measurable_fst.sub measurable_snd))

theorem measurable_shifted (hh : Start h) (hk : Measurable (Function.uncurry k)) :
    Measurable fun p : ((ℝ × Plane) × ℝ) × Plane =>
      k p.1.2 (p.1.1.2 - p.2 - (distance h p.1.1.1 p.1.2, 0)) := by
  have hd := measurable_distance hh
  exact hk.comp (measurable_fst.snd.prodMk ((measurable_fst.fst.snd.sub measurable_snd).sub
    ((hd.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)).prodMk measurable_const)))

/-- Reflect only the source times in (0,t). This preserves null sets on
the restricted product space for every observation time up to T. -/
theorem delayMap (ht : t ≤ T) :
    QuasiMeasurePreserving (fun p : ℝ × Plane => (t-p.1, p.2))
      ((volume.restrict (Ioo 0 t)).prod volume) ((volume.restrict (Ioo 0 T)).prod volume) := by
  have hm : MapsTo (fun τ => t-τ) (Ioo 0 t) (Ioo 0 T) :=
    fun _ hτ => ⟨sub_pos.mpr hτ.2, (sub_lt_self t hτ.1).trans_le ht⟩
  exact ((volume.measurePreserving_sub_left t).quasiMeasurePreserving.restrict hm).prodMap
    (QuasiMeasurePreserving.id volume)

/-- Joint absolute integrability in the lag and source point implies
existence of both successive Bochner integrals. -/
theorem integrable_integrand {n : ℕ} (hh : Start h) (ht : t ≤ T)
    (hb : Joint (Ioo 0 T) b) (hk : Measurable (Function.uncurry k)) (hA : A < ⊤)
    (hbound : ∀ τ, 0 < τ → ∀ w, ‖k τ w‖ₑ ≤
      A * ENNReal.ofReal (((radius w + Real.sqrt τ) ^ n)⁻¹))
    (hf : EnergyPoint.history h t n b y < ⊤) :
    Integrable (Function.uncurry (integrand h b k t y))
      ((volume.restrict (Ioo 0 t)).prod volume) := by
  have hm : Measurable fun p : ℝ × Plane =>
      k p.1 (y - p.2 - (distance h t p.1, 0)) :=
    (measurable_shifted hh hk).comp
      (((measurable_const (a := (t,y))).prodMk measurable_fst).prodMk measurable_snd)
  refine ⟨(hb.comp_quasiMeasurePreserving (delayMap ht)).smul hm.aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  exact ((lintegral_prod_le _).trans (integral_norm_le hA hbound)).trans_lt
    (ENNReal.mul_lt_top hA hf)

theorem integrates {n : ℕ} (hh : Start h) (ht : t ≤ T)
    (hb : Joint (Ioo 0 T) b) (hk : Measurable (Function.uncurry k)) (hA : A < ⊤)
    (hbound : ∀ τ, 0 < τ → ∀ w, ‖k τ w‖ₑ ≤
      A * ENNReal.ofReal (((radius w + Real.sqrt τ) ^ n)⁻¹))
    (hf : EnergyPoint.history h t n b y < ⊤) :
    Integrates (Ioo 0 t) univ (integrand h b k t y) (convolution h b k t y) := by
  have hi := integrable_integrand hh ht hb hk hA hbound hf
  constructor
  · rw [dx, Measure.restrict_univ]
    exact hi.prod_right_ae
  · rw [dx, Measure.restrict_univ]
    exact hi.integral_prod_left
  rw [dx, Measure.restrict_univ]
  rfl

/-- In particular there is no need to postulate absolute convergence as
part of a representation theorem for the energy data. -/
theorem convolutions (hp : P.Valid K) (hc : EnergyBounds K P c S) (hS : S < ⊤)
    (hj : J.Bounds A)
    (h₁ : ∀ i, Joint (Ioo 0 P.T) (c.first i))
    (h₂ : ∀ i j, Joint (Ioo 0 P.T) (c.second i j))
    (hm₁ : ∀ i, Measurable (Function.uncurry (J.first i)))
    (hm₂ : ∀ i j, Measurable (Function.uncurry (J.second i j)))
    (ht : t ∈ Ioo 0 P.T) (hy : y ∈ far) :
    Convolutions P.h c J t y (annularFlow P.h c J t y) := by
  refine ⟨fun i => convolution P.h (c.first i) (J.first i) t y,
    fun i j => convolution P.h (c.second i j) (J.second i j) t y, ?_, ?_, rfl⟩
  · intro i
    exact integrates hp.2.1 ht.2.le (h₁ i) (hm₁ i) hj.finite (hj.first i)
      (history_lt_top 0 hp hS ht hy (hc.first.mono fun _ hs hi => hs hi i))
  intro i j
  refine integrates hp.2.1 ht.2.le (h₂ i j) (hm₂ i j) hj.finite (hj.second i j)
    (history_lt_top 1 hp hS ht hy (ae_of_all _ fun s hs => ?_))
  exact ((hc.velocity s hs).second i j).weaken
    (mul_le_mul_right (show annulusNorm K P s ≤ profile K P s from le_self_add) S)

end Finn.EnergyVector
