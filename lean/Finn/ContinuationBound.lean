-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ContinuationBoundEnergy
public import Finn.ContinuationBoundGronwall

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation

open EnergyUnique InitialPerturb

/-! A uniform L⁴ bound on all fixed prefixes in a finite interval.
After cancellation the coefficient is determined by the fixed background.
Neither the datum nor the length of the interval needs to be small. -/

variable {Ω K : Set Plane} {a s T b : ℝ} {E f : Field} {h : Speed}
  {v w x : Flow} {G : Stress} {R : Flow → Flow}

/-- A constant Gronwall coefficient for all prefixes in the same background. -/
def backgroundRate (Ω : Set Plane) (v : Flow) : ℝ≥0∞ :=
  ladyConstant ^ 2 * (⨆ t ≥ (0 : ℝ), eLpNorm (v t) 4 (dx Ω)) ^ 4

private theorem backgroundRate_lt_top (hv : Background Ω E h v) :
    backgroundRate Ω v < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.pow_lt_top ladyConstant_lt_top) (ENNReal.pow_lt_top hv.four)

private theorem young_twice (d e : ℝ≥0∞) : 2 * d * e ≤ d ^ 2 + e ^ 2 := by
  by_cases hd : d = ⊤
  · simp [hd]
  by_cases he : e = ⊤
  · simp [he]
  lift d to ℝ≥0 using hd
  lift e to ℝ≥0 using he
  exact_mod_cast two_mul_le_add_sq d e

private theorem mixed_holder {u z : Field} (hu : MemLp u 2 (dx Ω)) (hz : MemLp z 2 (dx Ω)) :
    (∫⁻ y, ENNReal.ofReal (‖u y‖ ^ 2 * ‖z y‖ ^ 2) ∂dx Ω) ≤
      eLpNorm u 4 (dx Ω) ^ 2 * eLpNorm z 4 (dx Ω) ^ 2 := by
  let U := fun y => ‖u y‖
  let Z := fun y => ‖z y‖
  have hm : AEStronglyMeasurable (U * Z) (dx Ω) :=
    hu.aestronglyMeasurable.norm.mul hz.aestronglyMeasurable.norm
  have := four_four
  have hh : eLpNorm (U * Z) 2 (dx Ω) ≤ eLpNorm U 4 (dx Ω) * eLpNorm Z 4 (dx Ω) :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := U) (f := Z) (by norm_num : (0 : ℝ≥0∞) < 2)
  rw [show eLpNorm U 4 (dx Ω) = _ from eLpNorm_norm u hu.aestronglyMeasurable,
    show eLpNorm Z 4 (dx Ω) = _ from eLpNorm_norm z hz.aestronglyMeasurable] at hh
  rw [← mul_pow]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ bot_le hh 2)
  rw [norm_two_sq hm]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply, U, Z, ← mul_pow,
    ENNReal.ofReal_pow (by positivity : 0 ≤ ‖u y‖ * ‖z y‖),
    Real.eNorm_eq_ofReal (by positivity : 0 ≤ ‖u y‖ * ‖z y‖)]

private theorem column_bound {D : Force} (hD : MemLp D 2 (dx Ω)) :
    eLpNorm D 2 (dx Ω) ^ 2 ≤ Poincare.dirichlet Ω D := by
  rw [norm_two_sq hD.aestronglyMeasurable]
  refine lintegral_mono fun y => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (Extension.norm_le_matrixSize _) _)

/-- Young with the factor two keeps half of the dissipation available
for the final space-time Ladyzhenskaya estimate. -/
private theorem mixed_slice (hΩ : MeasurableSet Ω) (hv : Background Ω E h v)
    (hs : 0 ≤ s) (hz : ZeroTrace Ω (w s) (G s)) :
    2 * (∫⁻ y, ENNReal.ofReal (‖v s y‖ ^ 2 * ‖w s y‖ ^ 2) ∂dx Ω) ≤
      backgroundRate Ω v * EnergyTest.kinetic Ω w s + Poincare.dirichlet Ω (G s) := by
  have hsup := le_iSup₂ (f := fun (t : ℝ) (_ : t ≥ 0) => eLpNorm (v t) 4 (dx Ω)) s hs
  calc
    _ ≤ 2 * (eLpNorm (v s) 4 (dx Ω) ^ 2 *
        (ladyConstant * (eLpNorm (w s) 2 (dx Ω) * eLpNorm (G s) 2 (dx Ω)))) :=
      mul_le_mul_right ((mixed_holder (hv.weak.1 s hs) hz.1).trans
        (mul_le_mul_right (lady hΩ hz) _)) _
    _ = 2 * (ladyConstant * eLpNorm (v s) 4 (dx Ω) ^ 2 * eLpNorm (w s) 2 (dx Ω)) *
        eLpNorm (G s) 2 (dx Ω) := by ring
    _ ≤ _ := by
      refine (young_twice _ _).trans (add_le_add ?_ (column_bound hz.2.1))
      rw [mul_pow, mul_pow, ← pow_mul, backgroundRate, EnergyTest.kinetic]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ bot_le hsup 4) _) _

private theorem mixed_time (hΩ : MeasurableSet Ω) (hv : Background Ω E h v)
    (had : EnergyTest.Admissible Ω T w G) (hs : s ∈ Icc 0 T) :
    2 * StressEstimate.interaction Ω v w s ≤
      (∫⁻ r in Ioo 0 s, backgroundRate Ω v * EnergyTest.kinetic Ω w r) + stressMass Ω G s := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have ht : volume.restrict (Ioo 0 s) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo_right hs.2)
  have hG := had.grad.mono_measure (Measure.prod_mono ht le_rfl)
  have hm : AEMeasurable (fun r => Poincare.dirichlet Ω (G r))
      (volume.restrict (Ioo 0 s)) :=
    (Disc.integrable_matrixSize_sq hG).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      |>.lintegral_prod_right'
  rw [StressEstimate.interaction, stressMass, ← lintegral_add_right' _ hm,
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mono ht had.trace, ae_restrict_mem measurableSet_Ioo] with r hr hp
  exact mixed_slice hΩ hv hp.1.le hr

private theorem absorb {e d i a j : ℝ≥0∞} (hd : d < ⊤)
    (he : e + d ≤ a + i) (hi : 2 * i ≤ j + d) : e + d ≤ 2 * a + j := by
  apply ENNReal.le_of_add_le_add_right hd.ne
  calc
    _ ≤ e + d + (e + d) := add_le_add le_rfl le_add_self
    _ = 2 * (e + d) := (two_mul _).symm
    _ ≤ 2 * (a + i) := mul_le_mul_right he _
    _ ≤ _ := by rw [mul_add, add_assoc]; exact add_le_add le_rfl hi

/-- First bound the kinetic energy and the accumulated Dirichlet integral
together. All constants in this comparison are independent of w and G. -/
private theorem compare_energy (hΩ : MeasurableSet Ω) (hv : Background Ω E h v)
    (hf : Datum Ω f) (had : EnergyTest.Admissible Ω T w G)
    (he : ∀ r ∈ Icc 0 T, EnergyTest.kinetic Ω w r + stressMass Ω G r ≤
      eLpNorm f 2 (dx Ω) ^ 2 + StressEstimate.interaction Ω v w r) :
    ∀ s ∈ Icc 0 T, EnergyTest.kinetic Ω w s + stressMass Ω G s ≤
      energyMajorant (2 * eLpNorm f 2 (dx Ω) ^ 2) (backgroundRate Ω v) s := by
  let F := fun r => EnergyTest.kinetic Ω w r + stressMass Ω G r
  have hd (r : ℝ) (hr : r ∈ Icc 0 T) : stressMass Ω G r ≤ stressMass Ω G T :=
    lintegral_mono_set (Ioo_subset_Ioo_right hr.2)
  have hfin := stressMass_lt_top had.grad
  have hF : (⨆ r ∈ Icc 0 T, F r) < ⊤ :=
    lt_of_le_of_lt (iSup₂_le fun r hr => add_le_add
      (le_biSup (EnergyTest.kinetic Ω w) hr) (hd r hr))
      (ENNReal.add_lt_top.mpr ⟨had.sup_lt, hfin⟩)
  refine prefix_gronwall (F := F) (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.pow_lt_top hf.1.eLpNorm_lt_top)) (backgroundRate_lt_top hv) hF ?_
  intro r hr
  refine (absorb ((hd r hr).trans_lt hfin) (he r hr) (mixed_time hΩ hv had hr)).trans
    (add_le_add le_rfl (lintegral_mono fun t => ?_))
  exact mul_le_mul_right le_self_add _

/-- Quantitative fourth-power bound on every fixed prefix ending by b.
Pointwise kinetic energy and a gradient are needed only for the response. -/
theorem prefix_fourth (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hv : Background (exterior K a) E h v)
    (hf : Datum (exterior K a) f) (test : EnergyTest.Testing K)
    (hr : Response (exterior K a) h v f R) (hT : T ∈ Ioc 0 b)
    (hx : Prefix (exterior K a) R T x) :
    let Ω := exterior K a
    N Ω 0 T x ^ 4 ≤ ladyConstant ^ 2 *
      energyMajorant (2 * eLpNorm f 2 (dx Ω) ^ 2) (backgroundRate Ω v) b ^ 2 := by
  let Ω := exterior K a
  let M := energyMajorant (2 * eLpNorm f 2 (dx Ω) ^ 2) (backgroundRate Ω v) b
  have hΩ := Tested.measurable_exterior hK a
  obtain ⟨G, had, he⟩ := response_energy hK ha hE hh hv test hr hT.1 hx
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) :
      EnergyTest.kinetic Ω (R x) s + stressMass Ω G s ≤ M :=
    (compare_energy hΩ hv hf had he s hs).trans (energyMajorant_mono _ _ (hs.2.trans hT.2))
  have hsup : ∀ s ∈ Icc 0 T, eLpNorm (R x s) 2 (dx Ω) ^ 2 ≤ M :=
    fun s hs => le_self_add.trans (hb s hs)
  have hgrad : eLpNorm (Function.uncurry G) 2 (slab Ω 0 T) ^ 2 ≤ M :=
    (gradient_le_mass had.grad).trans (le_add_self.trans (hb T ⟨hT.1.le, le_rfl⟩))
  change N Ω 0 T x ^ 4 ≤ ladyConstant ^ 2 * M ^ 2
  rw [N, eLpNorm_congr_ae hx.2]
  refine (lady_spacetime hΩ had.meas had.grad had.trace
    (show M < ⊤ from ENNReal.ofReal_lt_top) hsup).trans ?_
  rw [sq M, ← mul_assoc]
  exact mul_le_mul_right hgrad _

/-- Uniform continuation control for arbitrary L² data on each finite
horizon. The same fourth root of the explicit bound works for every
endpoint in (0,b] and every trial fixed up to that endpoint. -/
theorem bounded (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hE : Lift E) (hh : Start h)
    (hv : Background (exterior K a) E h v) (hf : Datum (exterior K a) f)
    (test : EnergyTest.Testing K) (hr : Response (exterior K a) h v f R) :
    Bounded (exterior K a) R := by
  intro b _
  let Ω := exterior K a
  let M := energyMajorant (2 * eLpNorm f 2 (dx Ω) ^ 2) (backgroundRate Ω v) b
  have hM : M < ⊤ := ENNReal.ofReal_lt_top
  have hfin : ladyConstant ^ 2 * M ^ 2 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ladyConstant_lt_top) (ENNReal.pow_lt_top hM)
  refine ⟨(ladyConstant ^ 2 * M ^ 2) ^ (1 / 4 : ℝ),
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne, ?_⟩
  intro T hT x hx
  have he := prefix_fourth hK ha hE hh hv hf test hr hT hx
  have hp := ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← ENNReal.rpow_natCast_mul, show (↑(4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
    ENNReal.rpow_one] at hp
  exact hp

end Finn.Continuation
