-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ExtensionSource

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

open Adjoint KernelSpace

/-! ## Removing the initial time in the negative-time construction -/

variable {u : Field} {τ t : ℝ}

/-- A spatially uniform majorant, defined for positive lags. -/
def decayBound (u : Field) (τ : ℝ) : ℝ :=
  Real.sqrt (1 / (4 * Real.pi * τ)) * Real.sqrt (∫ z, ‖u z‖ ^ 2)

theorem density_sq_le (hτ : 0 < τ) (x : Plane) :
    (∫ z, heatDensity τ (x - z) ^ 2) ≤ 1 / (4 * Real.pi * τ) := by
  have hi : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity hτ]; exact one_ne_zero)
  rw [integral_sub_left_eq_self (fun z => heatDensity τ z ^ 2) volume x]
  calc
    _ ≤ ∫ z, (1 / (4 * Real.pi * τ)) * heatDensity τ z := by
      have hm := heatDensity_memLp hτ
      refine integral_mono ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm)
        (hi.const_mul _) fun z => ?_
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (heatDensity_nonneg hτ z)
      exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        (by positivity)
    _ = _ := by rw [integral_const_mul, integral_heatDensity hτ, mul_one]

/-- Cauchy-Schwarz and Gaussian normalization give decay at rate τ^(-1/2). -/
theorem norm_heat_le (hu : MemLp u 2 volume) (hτ : 0 < τ) (x : Plane) :
    ‖heat u τ x‖ ≤ decayBound u τ := by
  have h : MemLp (fun z => heatDensity τ (x - z)) 2 volume :=
    (heatDensity_memLp hτ).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume)
    (f := fun z => heatDensity τ (x - z)) (g := fun z => ‖u z‖)
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ => heatDensity_nonneg hτ _)
    (Eventually.of_forall fun _ => norm_nonneg _) (by simpa using h) (by simpa using hu.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, Real.norm_of_nonneg (heatDensity_nonneg hτ _)]
  exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (density_sq_le hτ x))
    (Real.sqrt_nonneg _))

theorem decayBound_tendsto (u : Field) : Tendsto (decayBound u) atTop (𝓝 0) := by
  have hd : Tendsto (fun τ : ℝ => 4 * Real.pi * τ) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hi : Tendsto (fun τ : ℝ => 1 / (4 * Real.pi * τ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  unfold decayBound
  simpa only [Real.sqrt_zero, zero_mul] using hi.sqrt.mul_const (Real.sqrt (∫ z, ‖u z‖ ^ 2))

/-- Uniform convergence of the negative-time extension to zero. -/
theorem backward_decay (hu : MemLp u 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atBot, ∀ y, ‖backward u t y‖ < ε := by
  have ht := (decayBound_tendsto u).comp (tendsto_neg_atBot_atTop (G := ℝ))
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_lt_atBot (0 : ℝ)] with s hs hs' y
  rw [backward, abs_of_neg hs']
  exact (norm_heat_le hu (neg_pos.mpr hs') _).trans_lt hs

/-- Heat propagation of a bounded field preserves its uniform bound. -/
theorem norm_heat_le_of_bound {v : Field} {M : ℝ} (hv : ∀ y, ‖v y‖ ≤ M) (hτ : 0 < τ)
    (x : Plane) : ‖heat v τ x‖ ≤ M := by
  have hi : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity hτ]; exact one_ne_zero)
  calc
    _ ≤ ∫ z, heatDensity τ (x-z) * M := by
      refine norm_integral_le_of_norm_le ((hi.comp_sub_left x).mul_const M)
        (Eventually.of_forall fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (heatDensity_nonneg hτ _)]
      exact mul_le_mul_of_nonneg_left (hv z) (heatDensity_nonneg hτ _)
    _ = _ := by
      rw [integral_mul_const, integral_sub_left_eq_self _ volume x, integral_heatDensity hτ, one_mul]

/-- The second Gaussian integral in the finite-past initial term exists
pointwise, even before using the energy identity. -/
theorem integrable_heat_backward (hu : MemLp u 2 volume) (ht : t < 0) (hτ : 0 < τ)
    (x : Plane) : Integrable (fun z => heatDensity τ (x - z) • backward u t z) := by
  have hi : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero (by rw [integral_heatDensity hτ]; exact one_ne_zero)
  have hc : Continuous (backward u t) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let s := fun y : Plane => (|t|, y - (t, (0 : ℝ)))
    have hs : Continuous s := by unfold s; fun_prop
    have h : ContinuousAt (Function.uncurry (heat u)) (s z) :=
      continuousAt_heat hu (abs_pos.mpr ht.ne) _
    exact h.comp (hs.continuousAt (x := z))
  refine ((hi.comp_sub_left x).mul_const (decayBound u |t|)).mono'
    ((hi.comp_sub_left x).aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun z => ?_
  rw [norm_smul, Real.norm_of_nonneg (heatDensity_nonneg hτ _)]
  exact mul_le_mul_of_nonneg_left (norm_heat_le hu (abs_pos.mpr ht.ne) _)
    (heatDensity_nonneg hτ _)

/-- The initial term in the Duhamel formula with lower endpoint −n. -/
def remainder (h : Speed) (u : Field) (n : ℕ) (t : ℝ) (y : Plane) : Vec :=
  heat (backward u (-(n : ℝ))) (t - (-(n : ℝ)))
    (y - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
      ShiftDrift.primitive (ShiftDrift.extendOne h) (-(n : ℝ)), 0))

theorem remainder_tendsto (hu : MemLp u 2 volume) (h : Speed) (ht : 0 < t) (y : Plane) :
    Tendsto (fun n => remainder h u n t y) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    ((decayBound_tendsto u).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine norm_heat_le_of_bound (fun x => ?_) (by linarith : 0 < t - -(n : ℝ)) _
  rw [backward, abs_neg, abs_of_pos hn']
  exact norm_heat_le hu hn' _

variable {G : Stress} {h : Speed} {L : HeatKernel} {A : ℝ}

/-- Truncate the source, keeping contributions strictly after −n. -/
def truncate (G : Stress) (n : ℕ) : Stress :=
  Function.curry ((Ioi (-(n : ℝ)) ×ˢ univ).indicator (Function.uncurry G))

theorem truncate_memLp (hG : MemLp (Function.uncurry G) 2 volume) (n : ℕ) :
    MemLp (Function.uncurry (truncate G n)) 2 volume :=
  hG.indicator (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet

/-- The restriction on G becomes a restriction on the time integral. -/
theorem potential_truncate (h : Speed) (L : HeatKernel) (G : Stress)
    (n : ℕ) (t : ℝ) (y : Plane) :
    potential h L (truncate G n) t y =
      ∫ s in Ioo (-(n : ℝ)) t, ∫ z : Plane,
        L (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
          ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0)) (G s z) := by
  let F := fun s => ∫ z : Plane,
    L (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
      ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0)) (G s z)
  have he : (∫ s in Iio t, (Ioi (-(n : ℝ))).indicator F s) =
      ∫ s in Ioo (-(n : ℝ)) t, F s := by
    rw [setIntegral_indicator measurableSet_Ioi, inter_comm, Ioi_inter_Iio]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs : -(n : ℝ) < s <;> simp [truncate, hs, F]

private theorem tendsto_past_integral {g : ℝ → Vec} (hi : IntegrableOn g (Iio t)) :
    Tendsto (fun n : ℕ => ∫ s in Ioo (-(n : ℝ)) t, g s) atTop (𝓝 (∫ s in Iio t, g s)) := by
  let S := fun n : ℕ => Ioo (-(n : ℝ)) t
  have hm : Monotone S := by
    intro a b hab s hs
    exact ⟨lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hab)) hs.1, hs.2⟩
  have he : (⋃ n, S n) = Iio t := by
    ext s
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.2
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_gt (-s)
      exact ⟨n, by linarith, hs⟩
  rw [← he] at hi ⊢
  exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioo) hm hi

theorem measurable_output (hh : Start h) (hL : Measurable (Function.uncurry L))
    (hG : MemLp (Function.uncurry G) 2 volume) :
    Measurable (Function.uncurry (potential h L G)) := by
  let g : Stress := Function.curry (hG.aemeasurable.mk (Function.uncurry G))
  have he : Function.uncurry G =ᵐ[volume] Function.uncurry g := hG.aemeasurable.ae_eq_mk
  rw [HardyLp.potential_congr_ae he]
  exact measurable_potential hh hL hG.aemeasurable.measurable_mk

/-- Lemma 8 gives absolute convergence. Measurability of the convergence
event permits changing the order of the two almost-everywhere quantifiers. -/
theorem potential_tendsto (hh : Start h) (hA : 0 ≤ A) (hL : ProjectedKernelBound L A)
    (hG : MemLp (Function.uncurry G) 2 volume) :
    ∀ᵐ y : Plane, ∀ᵐ t : ℝ,
      Tendsto (fun n => potential h L (truncate G n) t y) atTop (𝓝 (potential h L G t y)) := by
  obtain ⟨_, _, h₈⟩ := lemma8_eLpNorm A hA
  have hI := (h₈ h hh L hL G hG).1
  have hm := measurableSet_tendsto_fun (l := atTop)
    (fun n => measurable_output hh hL.1 (truncate_memLp hG n)) (measurable_output hh hL.1 hG)
  refine (Measure.ae_ae_comm (p := fun t y =>
    Tendsto (fun n => potential h L (truncate G n) t y) atTop (𝓝 (potential h L G t y))) hm).mp ?_
  filter_upwards [hI] with t ht
  filter_upwards [ht] with y hy
  simp_rw [potential_truncate]
  exact tendsto_past_integral hy.2

/-- A finite-past formula on the cylinder suffices. No convergence of the
Duhamel integrals or decay of the initial term is assumed. -/
def FiniteFormula (h : Speed) (L : HeatKernel) (u : Field) (G : Stress) (V : Flow) (T : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ᵐ y ∂dx far, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    V t y = remainder h u n t y + potential h L (truncate G n) t y

theorem FiniteFormula.output {V : Flow} {T : ℝ} (hd : FiniteFormula h L u G V T)
    (hh : Start h) (hA : 0 ≤ A) (hL : ProjectedKernelBound L A)
    (hu : MemLp u 2 volume) (hG : MemLp (Function.uncurry G) 2 volume) :
    ∀ᵐ y ∂dx far, ∀ᵐ t ∂volume.restrict (Ioo 0 T), V t y = potential h L G t y := by
  have hf : ∀ᵐ y ∂dx far, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ n : ℕ, 0 < n →
      V t y = remainder h u n t y + potential h L (truncate G n) t y := by
    simp only [ae_all_iff]
    exact hd
  filter_upwards [hf, ae_restrict_of_ae (potential_tendsto hh hA hL hG)] with y hy hlim
  filter_upwards [hy, ae_restrict_of_ae hlim, ae_restrict_mem measurableSet_Ioo] with t he ht hpos
  have hs := (remainder_tendsto hu h hpos.1 y).add ht
  rw [zero_add] at hs
  have hv : Tendsto (fun _ : ℕ => V t y) atTop (𝓝 (potential h L G t y)) :=
    hs.congr' ((eventually_gt_atTop 0).mono fun n hn => (he n hn).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hv

end Finn.Extension
