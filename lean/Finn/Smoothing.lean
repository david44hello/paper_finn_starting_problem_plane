-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Compact
public import Finn.SmoothingMild
public import Finn.TestedDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Smoothing

/-! One-unit smoothing before Lemma 5 and at the start of the strong
convergence argument in Lemma 6. The past time is always t - 1, even for
a drive starting more recently. -/

variable {K : Set Plane} {T : Evolution} {P : Window.Projection}
  {E : Field} {Q : Trajectory} {t : ℝ}

/-- Reuse the same projection law as in the weak convergence argument. -/
theorem projected_of_laws (h : Tested.ProjectionLaws K T P) : Projected K T P :=
  fun a ha v hv s t hst => (h a ha v hv s t hst).2

private theorem lift_le (hq : Q.Solution K T E) (s : ℝ) (p : ℝ≥0∞) :
    eLpNorm ((Q.lam * Q.h s) • E) p (dx (exterior K Q.a)) ≤
      eLpNorm E p volume * ENNReal.ofReal Q.lam :=
  (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (smul_le hq (Weak.drive_bounds hq.2.2.1 s) E p volume)

theorem past_mem (ha : Q.Admissible) (ht : t ∈ Q.I) : t-1 ∈ Q.I :=
  Tested.earlier ha ht (by linarith)

/-- The full exterior L⁸ norm, with no sizeX assumption on the past slice. -/
theorem oneUnit (hK : IsCompact K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Projected K T P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ Q : Trajectory, Q.Solution K T E → ∀ t ∈ Q.I,
      eLpNorm (Q.v t) 8 (dx (exterior K Q.a)) ≤ C *
        (eLpNorm (Q.v (t-1)) 4 (dx (exterior K Q.a)) + (Q.Z K + ENNReal.ofReal Q.lam)) := by
  obtain ⟨b⟩ := bounds hw hp hid one_pos (by norm_num : (4:ℝ) ≤ 8)
  let L₄ := eLpNorm E 4 volume
  let L₈ := eLpNorm E 8 volume
  have h₄ : L₄ < ⊤ := (Tested.lift_memLp hE).eLpNorm_lt_top
  have h₈ : L₈ < ⊤ := (Tested.lift_memLp hE).eLpNorm_lt_top
  have ha := b.afin
  have hc := b.constant_lt_top hE
  refine ⟨b.constant E + b.A * (1 + L₄) + L₈, by finiteness, ?_⟩
  intro Q hq t ht
  let Ω := exterior K Q.a
  let W := T.forward Q.a Q.h t (t-1) (Q.z E (t-1))
  let M := eLpNorm (Q.v (t-1)) 4 (dx Ω) + (Q.Z K + ENNReal.ofReal Q.lam)
  have hl : ENNReal.ofReal Q.lam ≤ M := le_add_self.trans le_add_self
  have hs := past_mem hq.2.2.1 ht
  have hst : t-(t-1) ∈ Ioc (0:ℝ) 1 := by simp
  have hi : eLpNorm W 8 (dx Ω) ≤ b.A * (1 + L₄) * M := by
    have h := b.initial hq hE _ hs _ hst
    rw [show t-(t-1) = 1 by ring, ENNReal.ofReal_ofNat, decay, Real.one_rpow,
      ENNReal.ofReal_one, mul_one] at h
    refine h.trans ?_
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_right ((eLpNorm_add_le (by norm_num)).trans
      (add_le_add le_self_add ((lift_le hq _ _).trans (mul_le_mul_right hl _)))) _
  have hm := b.mild hK hw (by norm_num) hE hq ht hst
  rw [ENNReal.ofReal_ofNat] at hm
  have he : Q.v t = (Q.z E t - W + W) - (Q.lam * Q.h t) • E := by
    rw [sub_add_cancel, Trajectory.z, add_sub_cancel_right]
  rw [he, add_mul, add_mul]
  exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add
      (hm.trans (mul_le_mul_right le_add_self _)) hi))
    ((lift_le hq _ _).trans (mul_le_mul_right hl _)))

/-- Every solution has finite local L⁶ supremum. The only velocity bound
used in this step is the L⁴ supremum from the definition of a solution. -/
theorem alpha_lt_top (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Projected K T P) :
    ∀ Q : Trajectory, Q.Solution K T E → Q.α K < ⊤ := by
  obtain ⟨C,hC,h⟩ := oneUnit hK.2.2.1 hE hw hp hid
  intro Q hq
  let Ω := exterior K Q.a
  let M := ⨆ s ∈ Q.I, eLpNorm (Q.v s) 4 (dx Ω)
  have hM : M < ⊤ := hq.2.2.2.2.2.2.1
  have hZ := hq.2.2.2.2.2.2.2.1
  have hvol : ENNReal.ofReal (2*2) ^ (1/12:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  refine lt_of_le_of_lt (b := C * (M + (Q.Z K + ENNReal.ofReal Q.lam)) *
    ENNReal.ofReal (2*2) ^ (1/12:ℝ)) ?_ (by finiteness)
  refine iSup₂_le fun t ht => ?_
  have hb := Compact.small_ball (Q.v t) Ω 2
  rw [inter_comm] at hb
  refine hb.trans (mul_le_mul_left ((h Q hq t ht).trans (mul_le_mul_right
    (add_le_add ?_ le_rfl) _)) _)
  exact le_biSup (fun s => eLpNorm (Q.v s) 4 (dx Ω)) (past_mem hq.2.2.1 ht)

/-- Final slices in Lemma 6, uniformly for the whole sequence. -/
theorem uniformEight (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Projected K T P) :
    ∀ Q t, Compact.SequenceData K T E Q t → Compact.UniformEight K Q t := by
  obtain ⟨C,hC,h⟩ := oneUnit hK.2.2.1 hE hw hp hid
  intro Q t hd
  obtain ⟨X,hX⟩ := hd.bounded
  obtain ⟨Z,hZ⟩ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd.vanish).bddAbove_range
  let M := C * (4 * ENNReal.ofReal X + (ENNReal.ofReal Z + 1))
  have hM : M < ⊤ := by unfold M; finiteness
  refine ⟨M.toReal, fun n => ?_⟩
  rw [ENNReal.ofReal_toReal hM.ne]
  have hq := hd.solution n
  have hs := past_mem hq.2.2.1 (hd.times n)
  have hv := four_le_sizeX (Far.measurable_slice hq hs)
  have hx := (le_biSup (fun s => sizeX (exterior K (Q n).a) ((Q n).v s)) hs).trans (hX n)
  have hz : (Q n).Z K ≤ ENNReal.ofReal Z := by
    have h' : ((Q n).Z K).toReal ≤ Z := hZ (mem_range_self n)
    exact (ENNReal.ofReal_toReal hq.2.2.2.2.2.2.2.1.ne).symm.le.trans (ENNReal.ofReal_le_ofReal h')
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume inter_subset_left)).trans
    ((h _ hq _ (hd.times n)).trans ?_)
  exact mul_le_mul_right (add_le_add (hv.trans (mul_le_mul_right hx _))
    (add_le_add hz (ENNReal.ofReal_le_one.mpr hq.2.1.2))) _

/-- The resulting L⁶ bound on the fluid part of the small disk, with the
power 1/12 independent of the sequence and of the selected times. -/
theorem uniformSmallBall (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Projected K T P)
    {Q : ℕ → Trajectory} {t : ℕ → ℝ} (hd : Compact.SequenceData K T E Q t) :
    ∃ M : ℝ, ∀ n, ∀ ρ ∈ Ioc (0:ℝ) 2,
      eLpNorm ((Q n).v (t n)) 6 (dx (exterior K (Q n).a ∩ disk ρ)) ≤
        ENNReal.ofReal M * ENNReal.ofReal (2 * ρ) ^ (1/12:ℝ) := by
  obtain ⟨M,hM⟩ := uniformEight hK hE hw hp hid _ _ hd
  refine ⟨M, fun n ρ hρ => ?_⟩
  let Ω := exterior K (Q n).a
  have hs : Ω ∩ disk ρ ⊆ disk ρ ∩ near Ω := fun y hy =>
    ⟨hy.2, hy.1, (show radius y < ρ from hy.2).trans_le hρ.2⟩
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hs)).trans
    ((Compact.small_ball _ _ ρ).trans (mul_le_mul_left (hM n) _))

end Finn.Smoothing
