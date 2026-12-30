-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ProbeLag

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

/-- Project and propagate a test back one unit of time. -/
def back (T : Evolution) (P : Window.Projection) (Q : Trajectory) (t : ℝ) (g : Field) :=
  T.adjoint Q.a Q.h t (t-1) (P Q.a g)

theorem back_bound (A : Operators K T P) (hd : Compact.SequenceData K T E Q t)
    (R : Region K Q V W) (G : Tests V g B) (q : ℝ) (hq : 1 < q) (hq' : q ≤ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      MemLp (back T P (Q n) (t n) (g n)) (ENNReal.ofReal q) (dx (exterior K (Q n).a)) ∧
      Solenoidal (exterior K (Q n).a) (back T P (Q n) (t n) (g n)) ∧
      eLpNorm (back T P (Q n) (t n) (g n)) (ENNReal.ofReal q)
        (dx (exterior K (Q n).a)) ≤ C := by
  obtain ⟨C,hC,hg⟩ := G.lower R.compact (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq))
    ((ENNReal.ofReal_le_ofReal hq').trans_eq (by norm_num))
  obtain ⟨D,_,hp⟩ := A.helmholtz q hq
  obtain ⟨L,_,hl⟩ := A.window 1 one_pos q hq _ le_rfl
  refine ⟨ENNReal.ofReal L * (ENNReal.ofReal D * C), by finiteness, fun n => ?_⟩
  have ha := (hd.solution n).1
  have hh := Tested.speed (hd.solution n).2.2.1
  obtain ⟨hm,hs,hb⟩ := hp _ ha _ ((G.mem n _).restrict _)
  have ht := sub_lt_self (t n) one_pos
  have h := A.compose.1 true q hq _ ha _ hh _ _ (neg_lt_neg ht) _ ⟨hm,hs⟩
  have hnorm := (hl _ ha _ hh (t n-1) (t n) (by simp)).1 _ hm hs |>.2
  simp only [sub_sub_cancel,decay,Real.one_rpow,mul_one] at hnorm
  exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq))).mpr
    (hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.eLpNorm_lt_top)),
    by simpa only [Window.velocity,Window.flow,ite_true,neg_neg,back] using h.2.1,
    hnorm.trans (mul_le_mul_right (hb.trans (mul_le_mul_right
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hg n)) _)) _)⟩

/-- Duality makes the squared norm of the returning test into a
pairing with another lagged velocity. -/
theorem vanish_two (A : Operators K T P) (hd : Compact.SequenceData K T E Q t)
    (R : Region K Q V W) (G : Tests V g B) :
    Tendsto (fun n => eLpNorm (back T P (Q n) (t n) (g n)) 2 (dx (exterior K (Q n).a)))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hback⟩ := back_bound A hd R G 2 (by norm_num) le_rfl
  rw [ENNReal.ofReal_ofNat] at hback
  let v (n : ℕ) := back T P (Q n) (t n) (g n)
  let Ω (n : ℕ) := exterior K (Q n).a
  have hv (n : ℕ) : Datum (Ω n) (v n) := ⟨(hback n).1,(hback n).2.1⟩
  have ht := lag_pair (v := v) (r := fun n => t n-1) A hd R G one_pos hC
    (Eventually.of_forall fun n => by simp)
    (Eventually.of_forall fun n => ⟨hv n,(hback n).2.2⟩)
  have hlim : Tendsto (fun n => (eLpNorm (v n) 2 (dx (Ω n))).toReal ^ 2) atTop (𝓝 0) := by
    refine ht.congr fun n => ?_
    have ha := (hd.solution n).1
    have hh := Tested.speed (hd.solution n).2.2.1
    have hs := sub_lt_self (t n) one_pos
    have hg := (G.mem n 2).restrict (Ω n)
    have hp : MemLp (g n) (ENNReal.ofReal (Real.conjExponent 2)) (dx (Ω n)) := by
      norm_num [Real.conjExponent]; exact hg
    have hm := DualMild.forward_datum A.window A.compose ha hh hs (hv n)
    have he := (A.dual _ ha _ hh _ _ hs 2 le_rfl 2 le_rfl _ hp).1 false _
      (show (Window.velocity T false).good (Ω n) (ENNReal.ofReal 2) (v n)
        by simpa [Window.velocity,Datum] using hv n)
      (EnergyTest.inner_integrable hm.1 hg)
    simp only [Window.flow,Bool.false_eq_true,↓reduceIte,Bool.not_false,neg_neg] at he
    refine he.trans ?_
    change pairing (Ω n) (v n) (v n) = _
    rw [← AnnulusBuild.two_inner (hv n).1 (hv n).1,real_inner_self_eq_norm_sq,
      AnnulusBuild.two,dite_eq_left (hv n).1,Lp.norm_toLp]
  have h₀ := ENNReal.tendsto_ofReal hlim.sqrt
  simp only [Real.sqrt_sq ENNReal.toReal_nonneg,Real.sqrt_zero,ENNReal.ofReal_zero] at h₀
  exact h₀.congr fun n => ENNReal.ofReal_toReal (hv n).1.eLpNorm_ne_top

end Finn.Probe
