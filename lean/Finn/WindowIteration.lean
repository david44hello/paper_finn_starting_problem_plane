-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.WindowIteration

theorem iterate_windows {δ L : ℝ} (hd : 0 < δ) (hL : 1 ≤ L) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧ ∀ f : ℝ → ℝ, 0 ≤ f 0 → f 0 ≤ η →
      (∀ s ∈ Icc (0:ℝ) 1, 8*L^2*f s < 1 →
        ∀ t ∈ Icc s (min 1 (s+δ)), f t ≤ 2*L*f s) →
      ∀ t ∈ Icc (0:ℝ) 1, f t ≤ C*f 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hcover : 1 ≤ (N : ℝ) * δ := ((div_lt_iff₀ hd).mp hN).le
  have hLpos : 0 < L := by linarith
  have hbase : 1 ≤ 2 * L := by linarith
  let C : ℝ := (2 * L) ^ N
  have hC : 1 ≤ C := one_le_pow₀ hbase
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hD : 0 < 16 * L ^ 2 * C := by positivity
  refine ⟨(16 * L ^ 2 * C)⁻¹, C, inv_pos.mpr hD, hC, ?_⟩
  intro f hf0 hsmall hstep
  have hscale : 16 * L ^ 2 * C * f 0 ≤ 1 := by
    calc
      16 * L ^ 2 * C * f 0 ≤ 16 * L ^ 2 * C * (16 * L ^ 2 * C)⁻¹ :=
        mul_le_mul_of_nonneg_left hsmall hD.le
      _ = 1 := mul_inv_cancel₀ hD.ne'
  have hbound : ∀ n : ℕ, n ≤ N →
      ∀ t ∈ Icc (0 : ℝ) (min 1 ((n : ℝ) * δ)),
        f t ≤ (2 * L) ^ n * f 0 := by
    intro n
    induction n with
    | zero =>
      intro _ t ht
      have ht0 : t ≤ 0 := by
        simpa using (le_min_iff.mp ht.2).2
      have heq : t = 0 := le_antisymm ht0 ht.1
      simp [heq]
    | succ n ih =>
      intro hn t ht
      have hn' : n ≤ N := (Nat.le_succ n).trans hn
      let s : ℝ := min 1 ((n : ℝ) * δ)
      have hs : s ∈ Icc (0 : ℝ) 1 := by
        exact ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) hd.le),
          min_le_left _ _⟩
      have hprev : f s ≤ (2 * L) ^ n * f 0 :=
        ih hn' s ⟨hs.1, le_rfl⟩
      have hpow : (2 * L) ^ n ≤ C :=
        pow_le_pow_right₀ hbase hn'
      have hfs : f s ≤ C * f 0 :=
        hprev.trans (mul_le_mul_of_nonneg_right hpow hf0)
      have hsmall_s : 8 * L ^ 2 * f s < 1 := by
        calc
          8 * L ^ 2 * f s ≤ 8 * L ^ 2 * (C * f 0) :=
            mul_le_mul_of_nonneg_left hfs (by positivity)
          _ = (16 * L ^ 2 * C * f 0) / 2 := by ring
          _ ≤ (1 : ℝ) / 2 :=
            div_le_div_of_nonneg_right hscale (by norm_num)
          _ < 1 := by norm_num
      rcases le_total t s with hts | hst
      · exact (ih hn' t ⟨ht.1, hts⟩).trans
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hbase (Nat.le_succ n)) hf0)
      · have ht1 : t ≤ 1 := (le_min_iff.mp ht.2).1
        have htd : t ≤ s + δ := by
          dsimp [s]
          rcases le_total (1 : ℝ) ((n : ℝ) * δ) with h | h
          · rw [min_eq_left h]
            exact ht1.trans (le_add_of_nonneg_right hd.le)
          · rw [min_eq_right h]
            have hu := (le_min_iff.mp ht.2).2
            rw [Nat.cast_succ, add_mul, one_mul] at hu
            exact hu
        calc
          f t ≤ 2 * L * f s :=
            hstep s hs hsmall_s t ⟨hst, le_min ht1 htd⟩
          _ ≤ 2 * L * ((2 * L) ^ n * f 0) :=
            mul_le_mul_of_nonneg_left hprev (by positivity)
          _ = (2 * L) ^ (n + 1) * f 0 := by
            rw [pow_succ]
            ring
  intro t ht
  exact hbound N le_rfl t (by rw [min_eq_left hcover]; exact ht)

end Finn.WindowIteration
