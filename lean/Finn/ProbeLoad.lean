-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ProbeProjected
public import Finn.HolderWindow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

/-- Weighting the source by the square root of the delay lets the
long-delay estimate extend uniformly down to delay zero. -/
def load (K : Set Plane) (T : Evolution) (Q : Trajectory) (t : ℝ) (E g : Field)
    (d : ℝ) := ENNReal.ofReal (d ^ (1/2:ℝ)) *
      ‖observe K T Q t (t-d) (Weak.source Q E (t-d)) g‖ₑ

theorem loads (A : Operators K T P) (hE : Lift E) (hd : Compact.SequenceData K T E Q t)
    (R : Region K Q V W) (G : Tests V g B) :
    Tendsto (fun n => ⨆ d : Delay, load K T (Q n) (t n) E (g n) d) atTop (𝓝 0) := by
  have hD : Smoothing.derivatives E 2 < ⊤ := ENNReal.add_lt_top.mpr
    ⟨(Tested.dx_memLp hE).eLpNorm_lt_top,(Tested.lap_memLp hE).eLpNorm_lt_top⟩
  have hf (n : ℕ) (r : ℝ) :
      MemLp (Weak.source (Q n) E r) 2 volume ∧
      eLpNorm (Weak.source (Q n) E r) 2 volume ≤ Smoothing.derivatives E 2 :=
    ⟨Tested.source_memLp hE _ _,(Smoothing.source_le (hd.solution n) (by norm_num) _).trans
      (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hd.solution n).2.1.2))⟩
  apply max_zero (fun n d => load K T (Q n) (t n) E (g n) d)
  intro σ hσ τ hτ b hb hlim
  have hs := hσ.tendsto_atTop
  have he := sequence_sub hd hs
  let r := fun n => t (σ n)-τ n
  have hr (n) : (t ∘ σ) n - r n = τ n := sub_sub_cancel _ _
  have hτ' := ENNReal.tendsto_ofReal (hlim.rpow_const (p := (1/2:ℝ)) (Or.inr (by norm_num)))
  rcases hb.1.eq_or_lt with e|h
  · obtain ⟨M,hM,hm⟩ := bounded A he (G.reindex hs) hD
    have hl := ENNReal.Tendsto.mul_const hτ' (Or.inr hM.ne)
    rw [← e, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), ENNReal.ofReal_zero, zero_mul] at hl
    refine tendsto_const_nhds.squeeze hl (fun _ => zero_le) fun n => ?_
    exact mul_le_mul_right (hm _ (r n) (by rw [hr]; exact hτ n) _
      (hf (σ n) (r n)).1 (hf (σ n) (r n)).2) _
  have hp := lag_project (v := fun n => Weak.source (Q (σ n)) E (r n)) (r := r)
    A he (R.reindex hs) (G.reindex hs) (half_pos h) hD
    (by
      filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self h))] with n hn
      rw [hr]
      exact ⟨hn.le,(hτ n).2⟩) (fun n => hf (σ n) (r n))
  refine tendsto_const_nhds.squeeze (tendsto_zero_iff_eNorm_tendsto_zero.mp hp)
    (fun _ => zero_le) fun n => ?_
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
    (Real.rpow_le_one (hτ n).1.le (hτ n).2 (by norm_num)))

theorem load_le (K : Set Plane) (T : Evolution) (Q : Trajectory) (t s : ℝ) (E g : Field)
    (hs : s ∈ Ioo (t-1) t) :
    ‖observe K T Q t s (Weak.source Q E s) g‖ₑ ≤
      ENNReal.ofReal ((t-s)^(-(1/2):ℝ)) * ⨆ d : Delay, load K T Q t E g d := by
  have h : t-s ∈ Delay := ⟨sub_pos.mpr hs.2,by linarith [hs.1]⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_right
    (le_iSup (fun d : Delay => load K T Q t E g d) ⟨t-s,h⟩) _)
  have h₀ := h.1
  simp only [load,sub_sub_cancel,← mul_assoc,← ENNReal.ofReal_mul
    (Real.rpow_nonneg h₀.le _),← Real.rpow_add h₀,neg_add_cancel,Real.rpow_zero,
    ENNReal.ofReal_one,one_mul]

end Finn.Probe
