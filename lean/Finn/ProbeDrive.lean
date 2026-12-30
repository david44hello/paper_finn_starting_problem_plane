-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ProbeProjected
public import Finn.ProbeImpulse
public import Finn.RestartNormDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

/-- A fixed spatial datum times a bounded scalar still pairs to zero. -/
theorem scaled (G : Tests V g B) (hf : MemLp E 2 volume) {c : ℕ → ℝ}
    (hc : ∀ n, c n ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => Weak.dot (c n • E) (g n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp (G.weak E hf))
  intro n
  simp only [Weak.dot,Pi.smul_apply,real_inner_smul_left,integral_const_mul,norm_mul,
    Real.norm_of_nonneg (hc n).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc n).2

theorem short_drive (A : Operators K T P) (hE : Lift E) (hv : VanishingBody K T)
    (hp : LiftMild.ProjectedRegular K T) (ht : EnergyTest.Testing K)
    (hs : MildWeak.SpatialLaws K T) (hd : Compact.SequenceData K T E Q t)
    (G : Tests V g B) (hr : ∀ n, r n < t n)
    (hl : Tendsto (fun n => t n - r n) atTop (𝓝 0)) :
    Tendsto (fun n => observe K T (Q n) (t n) (r n) ((Q n).lam • E) (g n)) atTop (𝓝 0) := by
  have he := ProbeImpulse.short A hE hv hp ht hs hd hr hl
  let y (n : ℕ) := (exterior K (Q n).a).indicator
    (T.projected (Q n).a (Q n).h (t n) (r n) ((Q n).lam • E))
  have hE₂ := Tested.lift_memLp (p := 2) hE
  have h₁ := scaled G hE₂ (c := fun n => (Q n).lam) (fun n => (hd.solution n).2.1)
  have h₂ : Tendsto (fun n => Weak.dot (y n - (Q n).lam • E) (g n)) atTop (𝓝 0) := by
    have hl' := ENNReal.Tendsto.mul_const (b := B) he (Or.inr G.finite.ne)
    rw [zero_mul] at hl'
    apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
    refine tendsto_const_nhds.squeeze hl' (fun _ => zero_le) fun n => ?_
    have hb := RestartNorm.pairing_le (q := 2) (p := 2) univ (y n - (Q n).lam • E) (g n)
    simp only [pairing,dx,Measure.restrict_univ] at hb
    exact hb.trans (mul_le_mul_right (G.bound n) _)
  have ha := h₂.add h₁
  rw [add_zero] at ha
  refine ha.congr' ?_
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1))] with n hn
  have hy : MemLp (y n - (Q n).lam • E) 2 volume :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (hn.trans (by finiteness))
  have hu := hy.add (hE₂.const_smul (Q n).lam)
  rw [sub_add_cancel] at hu
  rw [Tested.dot_sub_left (EnergyTest.inner_integrable hu (G.mem n 2))
    (EnergyTest.inner_integrable (hE₂.const_smul _) (G.mem n 2)),sub_add_cancel]
  exact Tested.dot_indicator_left (Tested.measurable_exterior A.body _) _ _

def pulse (K : Set Plane) (T : Evolution) (Q : Trajectory) (t : ℝ) (E g : Field)
    (d : ℝ) := ‖observe K T Q t (t-d) (Q.lam • E) g‖ₑ

theorem drives (A : Operators K T P) (hE : Lift E) (hv : VanishingBody K T)
    (hp : LiftMild.ProjectedRegular K T) (ht : EnergyTest.Testing K)
    (hs : MildWeak.SpatialLaws K T) (hd : Compact.SequenceData K T E Q t)
    (R : Region K Q V W) (G : Tests V g B) :
    Tendsto (fun n => ⨆ d : Delay, pulse K T (Q n) (t n) E (g n) d) atTop (𝓝 0) := by
  apply max_zero (fun n d => pulse K T (Q n) (t n) E (g n) d)
  intro σ hσ τ hτ b hb hlim
  have hs' := hσ.tendsto_atTop
  have he := sequence_sub hd hs'
  let r := fun n => t (σ n)-τ n
  have hr (n) : t (σ n) - r n = τ n := sub_sub_cancel _ _
  apply tendsto_zero_iff_eNorm_tendsto_zero.mp
  rcases hb.1.eq_or_lt with e|h
  · refine short_drive (r := r) A hE hv hp ht hs he (G.reindex hs')
      (fun n => sub_lt_self _ (hτ n).1) ?_
    simp_rw [hr]
    rwa [e]
  have hE₂ := Tested.lift_memLp (p := 2) hE
  refine lag_project (v := fun n => (Q (σ n)).lam • E) (r := r)
    A he (R.reindex hs') (G.reindex hs') (half_pos h) hE₂.eLpNorm_lt_top ?_ ?_
  · filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self h))] with n hn
    rw [hr]
    exact ⟨hn.le,(hτ n).2⟩
  intro n
  refine ⟨hE₂.const_smul _,?_⟩
  have hq := (hd.solution (σ n)).2.1
  rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal hq.1]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hq.2)

end Finn.Probe
