-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.EnergyTest

variable {Ω : Set Plane} {r s k : ℝ} {u v b e : Flow} {F G : Stress} {d : Speed}

/-- Absorption in a finite supremum. -/
private theorem absorb {M A : ℝ≥0∞} (hm : M < ⊤) (h : M ≤ M / 2 + A) : M ≤ 2 * A := by
  by_cases ha : A = ⊤
  · simp [ha]
  have hd : M / 2 ≠ ⊤ := by finiteness
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd, ha⟩) h
  rw [ENNReal.toReal_add hd ha, ENNReal.toReal_div, ENNReal.toReal_ofNat] at hh
  apply (ENNReal.toReal_le_toReal hm.ne (by finiteness : 2 * A ≠ ⊤)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  linarith

/-- Finite-window Gronwall estimate by scaling Young's inequality with 2k.
Integrating the feedback term costs at most half the running supremum.
The result is linear in the cost coefficient. -/
theorem window (hk : 0 < k) (hr : r ≤ k) (hu : Admissible Ω r u G)
    (he : ∀ s ∈ Icc 0 r, Balance Ω u b F G s)
    (C : ℝ) (hC : 1 ≤ C) (q : ℝ → Plane → ℝ≥0∞)
    (hq : ∀ t y, ENNReal.ofReal (2 * k * ‖b t y‖ ^ 2 + matrixSize (F t y) ^ 2) ≤
      ENNReal.ofReal C * q t y) :
    (⨆ s ∈ Icc 0 r, kinetic Ω u s) ≤ ENNReal.ofReal (2 * C) *
      (kinetic Ω u 0 + ∫⁻ t in Ioo 0 r, ∫⁻ y, q t y ∂dx Ω) := by
  let M := ⨆ s ∈ Icc 0 r, kinetic Ω u s
  let c := ENNReal.ofReal (2 * k)⁻¹
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
  apply absorb hu.sup_lt
  refine iSup₂_le fun s hs => ?_
  have hb := tested_bound hu hs (he s hs) hc (fun t y => ENNReal.ofReal C * q t y)
    (by
      intro t y
      refine (ENNReal.ofReal_le_ofReal
        (young_rate (u t y) (b t y) (F t y) (G t y) (by positivity : 0 < 2 * k))).trans ?_
      refine ENNReal.ofReal_add_le.trans (add_le_add ?_ (hq t y))
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ofReal_norm])
  have hc' : c * ENNReal.ofReal k = (2 : ℝ≥0∞)⁻¹ := by
    rw [show c = ENNReal.ofReal (2 * k)⁻¹ from rfl,
      ← ENNReal.ofReal_mul (by positivity),
      show (2 * k)⁻¹ * k = (2 : ℝ)⁻¹ by field_simp,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hsmall : c * M * ENNReal.ofReal s ≤ M / 2 := by
    rw [mul_comm c, mul_assoc, div_eq_mul_inv, ← hc']
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hs.2.trans hr)) _) _
  have hq' : (∫⁻ t in Ioo 0 s, ∫⁻ y, ENNReal.ofReal C * q t y ∂dx Ω) ≤
      ENNReal.ofReal C * ∫⁻ t in Ioo 0 r, ∫⁻ y, q t y ∂dx Ω := by
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right hs.2)) _
  have hi : kinetic Ω u 0 ≤ ENNReal.ofReal C * kinetic Ω u 0 :=
    le_mul_of_one_le_left bot_le (by simpa using ENNReal.ofReal_le_ofReal hC)
  refine (le_add_right le_rfl).trans (hb.trans ?_)
  rw [add_left_comm, mul_add]
  exact add_le_add hsmall (add_le_add hi hq')

def timeSource (e : Flow) : Flow := fun s y => deriv (fun r => e r y) s

/-- d ∂₁e - Δe in divergence form. For adjoints d(s) = -h(t-s). -/
def flux (d : Speed) (e : Flow) : Stress :=
  fun s y => ![d s • e s y - Dx 0 (e s) y, -Dx 1 (e s) y]

def cost (d : Speed) (e : Flow) (s : ℝ) (y : Plane) : ℝ≥0∞ :=
  ‖timeSource e s y‖ₑ ^ 2 + ‖Dx 0 (e s) y‖ₑ ^ 2 +
    ‖Dx 1 (e s) y‖ₑ ^ 2 + ‖d s • e s y‖ₑ ^ 2

theorem flux_sq (d : Speed) (e : Flow) (s : ℝ) (y : Plane) :
    matrixSize (flux d e s y) ^ 2 ≤
      2 * (‖Dx 0 (e s) y‖ ^ 2 + ‖Dx 1 (e s) y‖ ^ 2 + ‖d s • e s y‖ ^ 2) := by
  rw [matrixSize, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [flux, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (d s • e s y) (Dx 0 (e s) y)) 2
  nlinarith only [h, sq_nonneg (‖d s • e s y‖ - ‖Dx 0 (e s) y‖),
    sq_nonneg ‖Dx 1 (e s) y‖]

theorem cost_bound (hk : 0 < k) (d : Speed) (e : Flow) (s : ℝ) (y : Plane) :
    ENNReal.ofReal (2 * k * ‖timeSource e s y‖ ^ 2 + matrixSize (flux d e s y) ^ 2) ≤
      ENNReal.ofReal (2 * k + 2) * cost d e s y := by
  unfold cost
  have hsq (v : Vec) : ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ofReal_norm]
  simp_rw [hsq]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 ≤ 2 * k * (‖Dx 0 (e s) y‖ ^ 2 + ‖Dx 1 (e s) y‖ ^ 2 +
      ‖d s • e s y‖ ^ 2) := by positivity
  linarith only [flux_sq d e s y, hp, sq_nonneg ‖timeSource e s y‖]

theorem cost_adjoint (h : Speed) (t s : ℝ) (e : Flow) (Ω : Set Plane) :
    (∫⁻ r in Ioo 0 s, ∫⁻ y, cost (fun r => -h (t-r)) e r y ∂dx Ω) =
      Capacity.forcing Ω h t s e := by
  simp only [cost, dx, timeSource, Capacity.forcing, neg_smul, eNorm_neg]

/-- Subtract two homogeneous equations and add the weak equation for the
correction e. The resulting unknown is v - (u - e). -/
theorem compare_equations (hv : Momentum Ω (Ioo 0 r) d v 0)
    (hu : Momentum Ω (Ioo 0 r) d u 0) (he : Forced Ω r d e b F) :
    Forced Ω r d (v - (u - e)) b F := by
  intro φ hφ
  obtain ⟨iv, ev⟩ := forced_of_momentum hv φ hφ
  obtain ⟨iu, eu⟩ := forced_of_momentum hu φ hφ
  obtain ⟨ie, ee⟩ := he φ hφ
  have h : density d (v - (u - e)) b F φ =
      density d v 0 0 φ - density d u 0 0 φ + density d e b F φ := by
    funext p
    simp only [density, Pi.sub_apply, Pi.add_apply, inner_sub_left]
    ring
  rw [h]
  refine ⟨(iv.sub iu).add ie, ?_⟩
  rw [integral_add' (iv.sub iu) ie, integral_sub' iv iu, ev, eu, ee, sub_zero, add_zero]

end Finn.EnergyTest
