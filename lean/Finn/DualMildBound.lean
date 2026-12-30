-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildOperator
public import Finn.EnergyUniqueTesting

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

open EnergyUnique (magnitude norm_two_sq)

/-! The L¹ time norm of a tested response is controlled by the L²
norm of the terminal test. This estimate uses dissipation of just one
adjoint solution, avoiding a nonintegrable squared lag kernel. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection} {a k s t : ℝ}
  {v b : Flow} {F H : Stress} {h : Speed} {g : Field}

private theorem sqrt_sq (x : ℝ≥0∞) : (x ^ 2) ^ (1/2:ℝ) = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2:ℝ)*(1/2) = 1 by norm_num,
    ENNReal.rpow_one]

theorem orbit_energy (ht : Testing K) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hk : 0 < k) (hv : Admissible (exterior K a) k v H)
    (ev : Momentum (exterior K a) (Ioo 0 k) (reversed h t) v 0) :
    let Ω := exterior K a
    let M := eLpNorm (v 0) 2 (dx Ω)
    eLpNorm (Function.uncurry v) 2 (cylinder Ω k) ≤ ENNReal.ofReal k ^ (1/2:ℝ) * M ∧
    eLpNorm (magnitude H) 2 (cylinder Ω k) ≤ M := by
  intro Ω M
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have he := ht a ha k hk _ (reversed_measurable hh t) (reversed_bound hh t)
    v 0 0 H hv MemLp.zero MemLp.zero (forced_of_momentum ev)
  have hb (u : ℝ) (hu : u ∈ Icc 0 k) :
      kinetic Ω v u + EnergyUnique.stressMass Ω H u ≤ M ^ 2 := by
    have hx := tested_bound hv hu (he u hu) ENNReal.zero_ne_top (fun _ _ => 0) (by
      intro r y
      simp only [rate, Pi.zero_apply, inner_zero_left, pair, Finset.sum_const_zero,
        zero_mul, zero_add]
      exact le_of_eq (ENNReal.ofReal_eq_zero.mpr (by
        linarith only [sq_nonneg (matrixSize (H r y))])))
    simpa only [zero_mul, lintegral_zero, add_zero] using! hx
  constructor
  · have hx : eLpNorm (Function.uncurry v) 2 (cylinder Ω k) ^ 2 ≤
        ENNReal.ofReal k * M ^ 2 := by
      rw [norm_two_sq hv.meas, lintegral_prod _ (hv.meas.eNorm.pow_const (2:ℕ))]
      refine le_trans (b := ∫⁻ _ in Ioo (0:ℝ) k, M ^ 2) (lintegral_mono_ae ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have h := Ioo_subset_Icc_self hu
        exact (kinetic_eq (hv.mem h)).symm.le.trans ((le_add_right le_rfl).trans (hb u h))
      · rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2), sqrt_sq]
      using ENNReal.rpow_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/2)
  · have hx : EnergyUnique.stressMass Ω H k ≤ M ^ 2 :=
      le_add_self.trans (hb k (right_mem_Icc.mpr hk.le))
    rw [EnergyUnique.stressMass_eq_norm hv.grad] at hx
    simpa only [sqrt_sq] using ENNReal.rpow_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/2)

private theorem matrix_product {X : Type} [MeasurableSpace X] {μ : Measure X}
    {A B : X → Tensor} (ha : MemLp A 2 μ) (hb : MemLp B 2 μ) :
    eLpNorm (fun p => pair (A p) (B p)) 1 μ ≤
      eLpNorm (fun p => matrixSize (A p)) 2 μ * eLpNorm (fun p => matrixSize (B p)) 2 μ := by
  refine le_trans (eLpNorm_mono_real (pair_integrable ha hb).aestronglyMeasurable
    (fun p => Window.pair_le (A p) (B p))) ?_
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := fun p => matrixSize (A p))
    (f := fun p => matrixSize (B p)) zero_lt_one

def cost (Ω : Set Plane) (s t : ℝ) (b : Flow) (F : Stress) : ℝ≥0∞ :=
  eLpNorm (Function.uncurry b) 2 (cylinder Ω t) * ENNReal.ofReal (t-s) ^ (1/2:ℝ) +
    eLpNorm (magnitude F) 2 (cylinder Ω t)

theorem cost_finite (hb : MemLp (Function.uncurry b) 2 (cylinder Ω t))
    (hf : MemLp (Function.uncurry F) 2 (cylinder Ω t)) (s : ℝ) :
    cost Ω s t b F < ⊤ := by
  have hmass := EnergyUnique.stressMass_lt_top hf
  rw [EnergyUnique.stressMass_eq_norm hf] at hmass
  have hfin : eLpNorm (magnitude F) 2 (cylinder Ω t) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    rw [h] at hmass
    norm_num at hmass
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hb.eLpNorm_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top), hfin⟩

private theorem source_bound (hs : 0 ≤ s)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω t))
    (hf : MemLp (Function.uncurry F) 2 (cylinder Ω t))
    (hv : Admissible Ω (t-s) v H) {M : ℝ≥0∞}
    (h1 : eLpNorm (Function.uncurry v) 2 (cylinder Ω (t-s)) ≤
      ENNReal.ofReal (t-s) ^ (1/2:ℝ) * M)
    (h2 : eLpNorm (magnitude H) 2 (cylinder Ω (t-s)) ≤ M) :
    (∫⁻ u in Ioo s t, ‖source Ω b v F H t u‖ₑ) ≤ cost Ω s t b F * M := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let μ := (volume.restrict (Ioo s t)).prod (dx Ω)
  let V : Flow := fun u => v (t-u)
  let D : Stress := fun u => H (t-u)
  have hp := (lag_measure s t).prod (MeasurePreserving.id (dx Ω))
  have hV : MemLp (Function.uncurry V) 2 μ := (admissible_mem hv).comp_measurePreserving hp
  have hD : MemLp (Function.uncurry D) 2 μ := hv.grad.comp_measurePreserving hp
  have hV' : eLpNorm (Function.uncurry V) 2 μ ≤ ENNReal.ofReal (t-s) ^ (1/2:ℝ) * M :=
    (eLpNorm_comp_measurePreserving hv.meas hp).le.trans h1
  have hD' : eLpNorm (magnitude D) 2 μ ≤ M :=
    (eLpNorm_comp_measurePreserving (EnergyUnique.magnitude_measurable hv.grad) hp).le.trans h2
  have hb' := hb.mono_measure (time_mono Ω hs t)
  have hf' := hf.mono_measure (time_mono Ω hs t)
  have hw : Integrable (work b V F D) μ :=
    (inner_integrable hb' hV).sub (pair_integrable hf' hD)
  refine le_trans (b := ∫⁻ p, ‖work b V F D p‖ₑ ∂μ) ?_ ?_
  · rw [lintegral_prod _ hw.aestronglyMeasurable.eNorm]
    have hl := Measure.restrict_mono_set (volume : Measure ℝ) (Ioo_subset_Ioo_left (b := t) hs)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mono hl (slices hb), ae_mono hl (slices hf),
      (lag_measure s t).quasiMeasurePreserving.ae hv.trace] with u hu hu' hv'
    unfold source pairing
    rw [← integral_sub (inner_integrable hu hv'.1) (pair_integrable hu' hv'.2.1)]
    exact eNorm_integral_le_lintegral_eNorm _
  · have hi : eLpNorm (fun p : ℝ × Plane => inner ℝ (b p.1 p.2) (V p.1 p.2)) 1 μ ≤
        eLpNorm (Function.uncurry b) 2 μ * eLpNorm (Function.uncurry V) 2 μ := by
      simpa using! eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
        (f := Function.uncurry b) (g := Function.uncurry V) (μ := μ) (p := 2) (q := 2)
        (inner ℝ) 1 (continuous_fst.inner continuous_snd)
        (ae_of_all _ fun _ => by simpa using norm_inner_le_norm (𝕜 := ℝ) _ _)
        (zero_lt_one : (0 : ℝ≥0∞) < 1)
    rw [cost, add_mul, mul_assoc]
    refine lintegral_eNorm_le_eLpNorm_one.trans ?_
    have hp' := matrix_product hf' hD
    exact (eLpNorm_sub_le (f := fun p : ℝ × Plane => inner ℝ (b p.1 p.2) (V p.1 p.2))
      (g := fun p => pair (F p.1 p.2) (D p.1 p.2)) le_rfl).trans
        (add_le_add (hi.trans (mul_le_mul'
          (eLpNorm_mono_measure _ (time_mono Ω hs t)) hV'))
          (hp'.trans (mul_le_mul' (eLpNorm_mono_measure (magnitude F) (time_mono Ω hs t)) hD')))

theorem response_bound (ht : Testing K) (hw : Window K T) (hq : Window.Helmholtz K P)
    (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (hi : Adjoint.Diagonal K T) (hv : OrbitEquation K T a h t (t-s)) (hgrad : Gradient K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hs : 0 ≤ s) (hst : s < t)
    (hb : MemLp (Function.uncurry b) 2 (cylinder (exterior K a) t))
    (hf : MemLp (Function.uncurry F) 2 (cylinder (exterior K a) t))
    (hg : Probe (exterior K a) g) :
    let Ω := exterior K a
    (∫⁻ u in Ioo s t, ‖integralTest Ω (response T a h t b F) g u‖ₑ) ≤
      cost Ω s t b F * eLpNorm g 2 (dx Ω) := by
  intro Ω
  obtain ⟨⟨H,hH⟩,ev⟩ := hv g hg
  have heq := response_eq hw hq hd hp hgrad ha hh hs hg hb hf (H := H) hH
  obtain ⟨h1,h2⟩ := orbit_energy ht ha hh (sub_pos.mpr hst) hH ev
  rw [← eLpNorm_congr_ae (p := 2) (terminal_eq hi ha hh hg t)]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (source_bound hs hb hf hH h1 h2)
  filter_upwards [heq] with u hu
  exact congrArg (fun x : ℝ => ‖x‖ₑ) hu

end Finn.DualMild
