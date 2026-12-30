-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LateWork
public import Finn.Extension

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.LateSelect

open EnergyTest
variable {K Ω : Set Plane} {a R : ℝ} {h : Speed} {u z : Flow} {G : Stress} {E : Field}

private theorem choose_time (hR : 1 ≤ R) (had : Admissible Ω (2*R) z G)
    {B : ℝ≥0∞} (hb : B < ⊤)
    (hi : (∫⁻ r in Ioo 0 (2*R), Poincare.dirichlet Ω (G r)) ≤ B * ENNReal.ofReal R) :
    ∃ r ∈ Ioo R (2*R), ZeroTrace Ω (z r) (G r) ∧ Poincare.dirichlet Ω (G r) ≤ B + 1 := by
  have hr := zero_lt_one.trans_le hR
  have hsub : Ioo R (2*R) ⊆ Ioo 0 (2*R) := Ioo_subset_Ioo_left hr.le
  by_contra! hn
  have ht := ae_mono (Measure.restrict_mono_set volume hsub) had.trace
  have hlt : B < B + 1 := ENNReal.lt_add_right hb.ne one_ne_zero
  have hl := ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top hlt
  refine hl.not_ge ((le_trans ?_ (lintegral_mono_set hsub)).trans hi)
  have he : (B+1) * ENNReal.ofReal R = ∫⁻ _r in Ioo R (2*R), B+1 := by
    rw [setLIntegral_const, Real.volume_Ioo, show 2*R-R=R by ring]
  rw [he]
  refine lintegral_mono_ae ?_
  filter_upwards [ht,ae_restrict_mem measurableSet_Ioo] with r hz hx
  exact (hn r hx hz).le

private theorem column {D : Force} (hD : MemLp D 2 (dx Ω)) (i : Fin 2) :
    eLpNorm (fun y => D y i) 2 (dx Ω) ^ 2 ≤ Poincare.dirichlet Ω D := by
  rw [EnergyUnique.norm_two_sq (hD.eval i).aestronglyMeasurable]
  refine lintegral_mono fun y => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_le_pi_norm (D y) i).trans (Extension.norm_le_matrixSize _)) _)

/-- Every late doubling interval contains an energy slice with the
same gradient bound. The sequence is selected before compactness. -/
theorem slices (test : Testing K) (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hu : WeakSolution (exterior K a) E h 0 u)
    (hm : flowSize (exterior K a) u < ⊤) :
    let Ω := exterior K a
    ∃ (d : ℕ → ℝ) (D : ℕ → Force) (C : ℝ≥0∞), C < ⊤ ∧
      (∀ n, 0 ≤ d n) ∧ Tendsto d atTop atTop ∧
      (∀ n, ZeroTrace Ω (u (d n) + E) (D n)) ∧
      ∀ n (i : Fin 2), eLpNorm (fun y => D n y i) 2 (dx Ω) ≤ C := by
  intro Ω
  let z := fun r => u (r+1) + h (r+1) • E
  let L := LateWork.load Ω E (flowSize Ω u)
  let B := kinetic Ω z 0 + L * 2
  have h₀ : MemLp (z 0) 2 (dx Ω) :=
    (hu.1.1 _ (by norm_num)).add (((Tested.lift_memLp hE).restrict _).const_smul _)
  have hb : B < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.pow_lt_top h₀.eLpNorm_lt_top,
      ENNReal.mul_lt_top (LateWork.load_lt Ω hE hm) (by finiteness)⟩
  have choose (R : ℝ) (hr : 1 ≤ R) :
      ∃ s : ℝ, ∃ W : Force, R ≤ s ∧ ZeroTrace Ω (u s + E) W ∧ Poincare.dirichlet Ω W ≤ B+1 := by
    obtain ⟨G,hg,hi⟩ := LateWork.balance test hK ha hE hh hu hm (t := 2*R+1) (by linarith)
    rw [add_sub_cancel_right] at hg hi
    have h' : kinetic Ω z 0 + L * ENNReal.ofReal (2*R) ≤ B * ENNReal.ofReal R := by
      unfold B
      rw [add_mul,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,← mul_assoc L]
      exact add_le_add (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr hr)) le_rfl
    obtain ⟨r,hx,hz,hb'⟩ := choose_time hr hg hb (hi.trans h')
    have hr' : 1 ≤ r+1 := by linarith [hx.1]
    change ZeroTrace Ω (u (r+1) + h (r+1) • E) (G r) at hz
    rw [hh.2.2.2 _ hr',one_smul] at hz
    exact ⟨r+1,G r,by linarith [hx.1],hz,hb'⟩
  choose d D hd hz hg using fun n : ℕ => choose ((n:ℝ)+1) (by simp)
  have hdn (n : ℕ) : (n:ℝ) ≤ d n := (le_add_of_nonneg_right zero_le_one).trans (hd n)
  refine ⟨d,D,(B+1)^(1/2:ℝ), ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.mpr ⟨hb, ENNReal.one_lt_top⟩).ne,
    fun n => (Nat.cast_nonneg n).trans (hdn n),tendsto_atTop_mono hdn tendsto_natCast_atTop_atTop,
    hz,?_⟩
  intro n i
  have h := ENNReal.rpow_le_rpow ((column (hz n).2.1 i).trans (hg n)) (by norm_num : (0:ℝ) ≤ 1/2)
  rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2:ℝ)*(1/2) = 1 by norm_num,
    ENNReal.rpow_one] at h

end Finn.LateSelect
