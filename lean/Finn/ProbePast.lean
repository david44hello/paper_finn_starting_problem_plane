-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ProbeReturn
public import Finn.History
public import Finn.Pairings

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

private theorem interp {f : Field} {μ : Measure Plane}
    (hf : MemLp f 2 μ) (h : eLpNorm f (ENNReal.ofReal (6/5:ℝ)) μ ≤ D) :
    eLpNorm f (4/3) μ ≤ (D * (eLpNorm f 2 μ ^ (2:ℝ)) ^ (1/6:ℝ)) ^ (3/4:ℝ) := by
  have hc : Real.HolderConjugate (6/5) 6 := by constructor <;> norm_num
  have hm := hf.aestronglyMeasurable
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hm.eNorm (hm.eNorm.pow_const (1/3:ℝ))
  have hpow (x : ℝ≥0∞) : x * x ^ (1/3:ℝ) = x ^ (4/3:ℝ) := by
    rw [show (4/3:ℝ) = 1+(1/3) by norm_num,
      ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1/3),ENNReal.rpow_one]
  simp only [Pi.mul_apply,hpow,← ENNReal.rpow_mul,show (1/3:ℝ)*6 = 2 by norm_num] at hh
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2:ℝ≥0)) (by norm_num) hm
  norm_num only [ENNReal.coe_ofNat,NNReal.coe_ofNat] at he
  rw [Window.norm_formula hc.pos hm] at h
  have e : ENNReal.ofReal (4/3:ℝ) = 4/3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3)]; norm_num
  rw [← e,Window.norm_formula (by norm_num) hm,show (1 / (4/3):ℝ) = 3/4 by norm_num,he]
  exact ENNReal.rpow_le_rpow (hh.trans (mul_le_mul_left h _)) (by norm_num)

theorem vanish_dual (A : Operators K T P) (hd : Compact.SequenceData K T E Q t)
    (R : Region K Q V W) (G : Tests V g B) :
    Tendsto (fun n => eLpNorm (back T P (Q n) (t n) (g n)) (4/3) (dx (exterior K (Q n).a)))
      atTop (𝓝 0) := by
  obtain ⟨D,hD,h⟩ := back_bound A hd R G (6/5) (by norm_num) (by norm_num)
  obtain ⟨_,_,h₂⟩ := back_bound A hd R G 2 (by norm_num) le_rfl
  rw [ENNReal.ofReal_ofNat] at h₂
  have hl := (ENNReal.Tendsto.const_mul (a := D)
    (((vanish_two A hd R G).ennrpow_const (2:ℝ)).ennrpow_const (1/6:ℝ)) (Or.inr hD.ne)).ennrpow_const (3/4:ℝ)
  simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.zero_rpow_of_pos (by norm_num :
    (0:ℝ) < 1/6),mul_zero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 3/4)] at hl
  exact tendsto_const_nhds.squeeze hl (fun _ => zero_le) fun n =>
    interp (h₂ n).1 (h n).2.2

/-- For the incoming L⁴ datum at lag one, no global L² norm is needed.
The adjoint test is small in L² and bounded in L^(6/5). -/
theorem past (A : Operators K T P) (hE : Lift E) (hd : Compact.SequenceData K T E Q t)
    (R : Region K Q V W) (G : Tests V g B) :
    Tendsto (fun n => pairing (exterior K (Q n).a)
      (T.forward (Q n).a (Q n).h (t n) (t n-1) ((Q n).z E (t n-1))) (g n))
      atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := Weak.history A.body hE Weak.embedding Q t hd
  have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    (vanish_dual A hd R G) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hl
  apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze hl (fun _ => zero_le) fun n => ?_
  have hq := hd.solution n
  have hh := Tested.speed hq.2.2.1
  have ht := sub_lt_self (t n) one_pos
  have hs := Tested.earlier hq.2.2.1 (hd.times n) ht
  have hm := Tested.z_memLp hE hq hs
  have hz := hq.2.2.2.2.2.1 _ hs
  have hg := (G.mem n (4/3)).restrict (exterior K (Q n).a)
  have hmg : MemLp (g n) (ENNReal.ofReal (Real.conjExponent 4)) (dx (exterior K (Q n).a)) := by
    norm_num [Real.conjExponent, ENNReal.ofReal_div_of_pos]; exact hg
  have hv := (Tested.velocity_mem A.window (by norm_num) (by finiteness) hq.1 hh ht hm hz).1
  have := Tested.conjugate
  have he := (A.dual _ hq.1 _ hh _ _ ht 4 (by norm_num) 4 le_rfl _ hmg).1 false _
    ⟨by simpa using hm,hz⟩ (Tested.integrable_inner hv hg)
  simp only [Window.flow,Bool.false_eq_true,↓reduceIte,Bool.not_false,neg_neg] at he
  rw [he]
  obtain ⟨_,_,hp⟩ := A.helmholtz (4/3) (by norm_num)
  have hconj : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
  have heq : ENNReal.ofReal (4/3:ℝ) = 4/3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3)]; norm_num
  rw [heq] at hp
  obtain ⟨hg₁,hg₂,_⟩ := hp _ hq.1 _ hg
  have hj := (Tested.velocity_mem A.window (by norm_num [ENNReal.toReal_div])
    (by finiteness) hq.1 hh ht hg₁ hg₂).2.eLpNorm_lt_top
  have hpair := Window.pairing_le (Ω := exterior K (Q n).a) (f := (Q n).z E (t n-1))
    (g := back T P (Q n) (t n) (g n)) hconj
  rw [heq,ENNReal.ofReal_ofNat] at hpair
  have hmass := (hb n _ hs).1
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (Tested.measurable_exterior A.body _).nullMeasurableSet]
    at hmass
  exact (hpair hm hj).trans (mul_le_mul_left hmass _)

end Finn.Probe
