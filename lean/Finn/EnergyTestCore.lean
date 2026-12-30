-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.CapacityEnergy
public import Finn.Poincare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

/-! The common zero-boundary energy test in Lemmas 3 and 9. The pressure
drops out against solenoidal tests. The sign convention is
u_t + d ∂₁u - Δu + ∇p = b + div F. -/

abbrev cylinder (Ω : Set Plane) (r : ℝ) :=
  (volume.restrict (Ioo 0 r)).prod (dx Ω)

def density (d : Speed) (u b : Flow) (F : Stress) (φ : Flow) (p : ℝ × Plane) : ℝ :=
  inner ℝ (u p.1 p.2) (deriv (fun s => φ s p.2) p.1 +
    d p.1 • Dx 0 (φ p.1) p.2 + lap (φ p.1) p.2) -
    pair (F p.1 p.2) (grad (φ p.1) p.2) + inner ℝ (b p.1 p.2) (φ p.1 p.2)

def Forced (Ω : Set Plane) (r : ℝ) (d : Speed) (u b : Flow) (F : Stress) : Prop :=
  ∀ φ, Test Ω (Ioo 0 r) φ →
    Integrable (density d u b F φ) (volume.prod (dx Ω)) ∧
    (∫ p, density d u b F φ p ∂volume.prod (dx Ω)) = 0

theorem forced_of_momentum {Ω : Set Plane} {r : ℝ} {d : Speed} {u : Flow} {F : Stress}
    (hu : Momentum Ω (Ioo 0 r) d u F) : Forced Ω r d u 0 F := by
  intro φ hφ
  unfold density
  simpa only [Pi.zero_apply, inner_zero_left, add_zero] using hu φ hφ

/-- Traces, energy class, and weak continuity are the qualitative hypotheses
needed to use the solution itself as a test. -/
structure Admissible (Ω : Set Plane) (r : ℝ) (u : Flow) (G : Stress) : Prop where
  meas : AEStronglyMeasurable (Function.uncurry u) (cylinder Ω r)
  bounded : (⨆ s ∈ Icc 0 r, eLpNorm (u s) 2 (dx Ω)) < ⊤
  grad : MemLp (Function.uncurry G) 2 (cylinder Ω r)
  trace : ∀ᵐ s ∂volume.restrict (Ioo 0 r), ZeroTrace Ω (u s) (G s)
  sol : ∀ s ∈ Icc 0 r, Solenoidal Ω (u s)
  weak : ∀ v : Field, MemLp v 2 (dx Ω) →
    ContinuousOn (fun s => pairing Ω (u s) v) (Icc 0 r)

def kinetic (Ω : Set Plane) (u : Flow) (s : ℝ) := eLpNorm (u s) 2 (dx Ω) ^ 2

def rate (v b : Vec) (F G : Tensor) : ℝ :=
  2 * (inner ℝ b v - pair F G - matrixSize G ^ 2)

/-- The signed energy identity. Integrability is explicit for the signed
term. All estimates below are in the extended nonnegative reals. -/
def Balance (Ω : Set Plane) (u b : Flow) (F G : Stress) (s : ℝ) : Prop :=
  let R := fun p : ℝ × Plane => rate (u p.1 p.2) (b p.1 p.2) (F p.1 p.2) (G p.1 p.2)
  Integrable R (cylinder Ω s) ∧
    (kinetic Ω u s).toReal = (kinetic Ω u 0).toReal + ∫ p, R p ∂cylinder Ω s

/-- Classical input. The usual energy identity for weak zero-trace solutions
on the fluid domain, with L² body and divergence forcing. No cutoff,
evolution operator or uniform constant occurs here. -/
def Testing (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ r : ℝ, 0 < r → ∀ d : Speed, Measurable d →
    (∀ s, |d s| ≤ 1) → ∀ (u b : Flow) (F G : Stress),
    let Ω := exterior K a
    Admissible Ω r u G → MemLp (Function.uncurry b) 2 (cylinder Ω r) →
    MemLp (Function.uncurry F) 2 (cylinder Ω r) → Forced Ω r d u b F →
    ∀ s ∈ Icc 0 r, Balance Ω u b F G s

variable {K Ω : Set Plane} {r s k : ℝ} {u b : Flow} {F G : Stress}

theorem Admissible.mem (hu : Admissible Ω r u G) (hs : s ∈ Icc 0 r) :
    MemLp (u s) 2 (dx Ω) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  exact lt_of_le_of_lt (le_biSup (fun t => eLpNorm (u t) 2 (dx Ω)) hs) hu.bounded

theorem Admissible.sup_lt (hu : Admissible Ω r u G) :
    (⨆ s ∈ Icc 0 r, kinetic Ω u s) < ⊤ := by
  refine lt_of_le_of_lt (iSup₂_le fun s hs => ?_) (ENNReal.pow_lt_top hu.bounded (n := 2))
  exact pow_le_pow_left₀ bot_le (le_biSup (fun t => eLpNorm (u t) 2 (dx Ω)) hs) 2

theorem kinetic_eq (hu : MemLp (u s) 2 (dx Ω)) :
    kinetic Ω u s = ∫⁻ y, ‖u s y‖ₑ ^ 2 ∂dx Ω := by
  rw [kinetic, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by finiteness)
    hu.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_two,
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  simp_rw [ENNReal.rpow_two]

theorem young_pair (F G : Tensor) :
    -(2 * pair F G) ≤ matrixSize F ^ 2 + matrixSize G ^ 2 := by
  rw [matrixSize, matrixSize, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    pair, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := (neg_le_abs (inner ℝ (F i) (G i))).trans (abs_real_inner_le_norm _ _)
  nlinarith only [h, sq_nonneg (‖F i‖ - ‖G i‖)]

theorem young_rate (v b : Vec) (F G : Tensor) {L : ℝ} (hL : 0 < L) :
    rate v b F G + matrixSize G ^ 2 ≤
      L⁻¹ * ‖v‖ ^ 2 + (L * ‖b‖ ^ 2 + matrixSize F ^ 2) := by
  have hy : 2 * inner ℝ b v ≤ L⁻¹ * ‖v‖ ^ 2 + L * ‖b‖ ^ 2 := by
    have hb := (le_abs_self (inner ℝ b v)).trans (abs_real_inner_le_norm _ _)
    apply le_of_mul_le_mul_left _ hL
    rw [mul_add, ← mul_assoc L L⁻¹, mul_inv_cancel₀ hL.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hb hL.le, sq_nonneg (L * ‖b‖ - ‖v‖)]
  unfold rate
  linarith only [young_pair F G, hy]

private theorem signed_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

/-- Integrate a pointwise bound on work plus one copy of the dissipation.
Only the signed energy identity uses a real integral. The upper bound q
can itself be nonmeasurable or infinite. -/
theorem tested_bound (hu : Admissible Ω r u G) (hs : s ∈ Icc 0 r)
    (he : Balance Ω u b F G s) {c : ℝ≥0∞} (hc : c ≠ ⊤) (q : ℝ → Plane → ℝ≥0∞)
    (hq : ∀ t y, ENNReal.ofReal
        (rate (u t y) (b t y) (F t y) (G t y) + matrixSize (G t y) ^ 2) ≤
      c * ‖u t y‖ₑ ^ 2 + q t y) :
    kinetic Ω u s + (∫⁻ t in Ioo 0 s, Poincare.dirichlet Ω (G t)) ≤
      kinetic Ω u 0 + (c * (⨆ t ∈ Icc 0 r, kinetic Ω u t) * ENNReal.ofReal s +
        ∫⁻ t in Ioo 0 s, ∫⁻ y, q t y ∂dx Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let R := fun p : ℝ × Plane => rate (u p.1 p.2) (b p.1 p.2) (F p.1 p.2) (G p.1 p.2)
  let D := fun p : ℝ × Plane => matrixSize (G p.1 p.2) ^ 2
  have hG : MemLp (Function.uncurry G) 2 (cylinder Ω s) :=
    hu.grad.mono_measure (Measure.prod_mono
      (Measure.restrict_mono_set _ (Ioo_subset_Ioo_right hs.2)) le_rfl)
  have hD : Integrable D (cylinder Ω s) := Disc.integrable_matrixSize_sq hG
  have hpos : 0 ≤ ∫ p, D p ∂cylinder Ω s := integral_nonneg fun _ => sq_nonneg _
  have hdis : (∫⁻ t in Ioo 0 s, Poincare.dirichlet Ω (G t)) =
      ENNReal.ofReal (∫ p, D p ∂cylinder Ω s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ fun _ => sq_nonneg _),
      lintegral_prod _ hD.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    rfl
  have hR : Integrable R (cylinder Ω s) := he.1
  have hfin : kinetic Ω u s ≠ ⊤ :=
    (ENNReal.pow_lt_top (hu.mem hs).eLpNorm_lt_top).ne
  rw [hdis, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hpos,
    he.2, add_assoc, ← integral_add hR hD]
  refine ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_toReal_le
    ((signed_le (hR.add hD)).trans ?_))
  rw [lintegral_prod _ (hR.add hD).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  let M := ⨆ t ∈ Icc 0 r, kinetic Ω u t
  have hconst : (∫⁻ _t in Ioo 0 s, c * M) = c * M * ENNReal.ofReal s := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
  rw [← hconst, ← lintegral_add_left measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' : t ∈ Icc 0 r := ⟨ht.1.le, ht.2.le.trans hs.2⟩
  have hm := hu.mem ht'
  refine (lintegral_mono (μ := dx Ω) (hq t)).trans ?_
  have hmeas : AEMeasurable (fun y => c * ‖u t y‖ₑ ^ 2) (dx Ω) :=
    aemeasurable_const.mul (hm.aestronglyMeasurable.eNorm.pow_const 2)
  rw [lintegral_add_left' hmeas, lintegral_const_mul' _ _ hc,
    ← kinetic_eq hm]
  exact add_le_add (mul_le_mul_right (le_biSup (kinetic Ω u) ht') _) le_rfl

/-- Lemma 9 uses just the divergence forcing. Young's inequality leaves
exactly one copy of the Dirichlet integral, with no window loss. -/
theorem poincare_energyBound (ht : Testing K) : Poincare.EnergyBound K 1 := by
  intro P hP
  dsimp only
  intro G hG hg
  obtain ⟨ha, hh, hr, _, hf, hz, hinit, hsol, hweak, hm⟩ := hP
  let Ω := exterior K P.a
  have hu : Admissible Ω P.T P.z G := ⟨hz.1, hz.2.1, hG, hg, hsol, hweak⟩
  have hd (t : ℝ) : |P.h t| ≤ 1 := by
    have hl : 0 ≤ P.h t := by
      rcases le_total t 0 with h|h
      · exact (hh.2.2.1 t h).ge
      · exact (hh.2.2.1 0 le_rfl).ge.trans (hh.2.1 h)
    rw [abs_of_nonneg hl]
    rcases le_total t 1 with h|h
    · exact (hh.2.1 h).trans (hh.2.2.2 1 le_rfl).le
    · exact (hh.2.2.2 t h).le
  have hs : P.T ∈ Icc 0 P.T := ⟨hr.le, le_rfl⟩
  have he := ht P.a ha P.T hr P.h hh.1.measurable hd P.z 0 P.f G hu
    (by exact MemLp.zero) hf (forced_of_momentum hm) P.T hs
  have hb := tested_bound hu hs he (c := 0) ENNReal.zero_ne_top
    (fun t y => ENNReal.ofReal (matrixSize (P.f t y) ^ 2)) (by
      intro t y
      rw [zero_mul, zero_add]
      apply ENNReal.ofReal_le_ofReal
      simp only [rate, Pi.zero_apply, inner_zero_left]
      linarith only [young_pair (P.f t y) (G t y)])
  rw [zero_mul, zero_mul, zero_add, kinetic, kinetic, eLpNorm_congr_ae hinit] at hb
  rw [ENNReal.ofReal_one, one_mul]
  exact le_trans (le_add_self) hb

end Finn.EnergyTest
