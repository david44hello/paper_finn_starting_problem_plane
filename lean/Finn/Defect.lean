-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.WeakMeasure
public import Finn.DotHolder

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Weak

open _root_.Finn.Compact

/-- Integration of the adjoint errors on the bounded time window. The
Stieltjes term only uses the total change in speed. -/
theorem defect_le {K : Set Plane} {T : Evolution} {E g : Field} {P : Trajectory}
    {t k M D : ℝ} (hp : P.Admissible) (hk : 1 ≤ k) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hz : eLpNorm ((exterior K P.a).indicator (P.z E (t-k))) 4 volume ≤ ENNReal.ofReal M)
    (hb : ∀ r, eLpNorm (source P E r) 4 volume ≤ ENNReal.ofReal D ∧
      eLpNorm (P.lam • E) 4 volume ≤ ENNReal.ofReal D)
    (hfin : mismatch K T P t g k < ⊤) :
    |defect K T E P t g k| ≤ (M + D*k + D) * (mismatch K T P t g k).toReal := by
  let δ := (mismatch K T P t g k).toReal
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg
  have hΔ (τ : ℝ) (hτ : τ ∈ Icc 0 k) :
      eLpNorm (diff K T P t g τ) (4/3) volume ≤ ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_toReal hfin.ne]
    exact le_biSup (fun r => eLpNorm (diff K T P t g r) (4/3) volume) hτ
  have h₁ := DotHolder.dot_le hM hδ hz (hΔ k ⟨by linarith, le_rfl⟩)
  have h₂ : |∫ r in Ioo (t-k) t, dot (source P E r) (diff K T P t g (t-r))| ≤ D * δ * k := by
    have hmeas : volume.real (Ioo (t-k) t) = k := by
      rw [Measure.real, Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal (by linarith)]
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := D * δ)
      (by rw [Real.volume_Ioo]; finiteness) ?_).trans (by rw [hmeas])
    rintro r ⟨hr,hr'⟩
    rw [Real.norm_eq_abs]
    exact DotHolder.dot_le hD hδ (hb r).1 (hΔ _ ⟨by linarith,by linarith⟩)
  have h₃ : |∫ r in Ioo (t-k) t, dot (P.lam • E) (diff K T P t g (t-r)) ∂P.h.measure| ≤
      D * δ := by
    rw [← Real.norm_eq_abs]
    have hm : P.h.measure (Ioo (t-k) t) < ⊤ := by
      exact (measure_mono Ioo_subset_Ioc_self).trans_lt
        (by rw [StieltjesFunction.measure_Ioc]; finiteness)
    refine (norm_setIntegral_le_of_norm_le_const (C := D * δ) hm ?_).trans
      (mul_le_of_le_one_right (by positivity) (WeakMeasure.mass_le_one P hp _ _))
    rintro r ⟨hr,hr'⟩
    rw [Real.norm_eq_abs]
    exact DotHolder.dot_le hD hδ (hb r).2 (hΔ _ ⟨by linarith,by linarith⟩)
  exact (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by dsimp [δ]; ring))

/-- Bounds used for all previous times in Lemma 6. -/
def History (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ P t, SequenceData K T E P t → ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ s ∈ (P n).I,
    eLpNorm ((exterior K (P n).a).indicator ((P n).z E s)) 4 volume ≤ ENNReal.ofReal M ∧
    eLpNorm (filled K E (P n) s) 4 volume ≤ ENNReal.ofReal M

def SourceControl (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ P t, SequenceData K T E P t → ∀ g, test g → ∀ k ≥ 1,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |forceTerm K T (P n) (t n) g k| ≤ B * ((P n).Z K).toReal

theorem boundedPairings {K : Set Plane} {T : Evolution} {E : Field}
    (hhist : History K T E) (hcontrol : SourceControl K T E) (hv : VanishingBody K T)
    (hlift : ∃ D : ℝ, 0 ≤ D ∧ ∀ P : Trajectory, P.Admissible → P.lam ∈ Icc (0:ℝ) 1 →
      ∀ r, eLpNorm (source P E r) 4 volume ≤ ENNReal.ofReal D ∧
        eLpNorm (P.lam • E) 4 volume ≤ ENNReal.ofReal D)
    (hheat : ∀ g, test g → ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Speed, ∀ t k : ℝ, 1 ≤ k →
      eLpNorm (freeAdjoint h t k g) (4/3) volume ≤ ENNReal.ofReal (C * k ^ (-1/4:ℝ))) :
    BoundedPairings K T E := by
  intro P t hd g hg
  obtain ⟨M,hM,hm⟩ := hhist P t hd
  obtain ⟨C,hC,hc⟩ := hheat g hg
  obtain ⟨D,hD,hb⟩ := hlift
  refine ⟨M*C,by positivity,?_⟩
  intro k hk
  obtain ⟨B,hB,hf⟩ := hcontrol P t hd g hg k hk
  have hk' : 0 < k := by linarith
  have herr : Tendsto (fun n => mismatch K T (P n) (t n) g k) atTop (𝓝 0) :=
    hv (fun n => (P n).a) (fun n => (P n).h) t g k
      ⟨hd.shrink,fun n => ⟨(P n).h.mono',drive_bounds (hd.solution n).2.2.1⟩,hg.1,hg.2,hk'⟩
  refine ⟨max B (M + D*k + D),le_max_of_le_left hB,?_⟩
  filter_upwards [hf,herr.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn hfin
  have hsol := hd.solution n
  have hp := hsol.2.2.1
  have hprev := WeakMeasure.previous_mem _ hp (hd.times n) hk
  obtain ⟨hz,hv₀⟩ := hm n _ hprev
  refine ⟨?_,hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg),?_⟩
  · unfold past
    rw [mul_assoc]
    exact DotHolder.dot_le hM (by positivity) hv₀ (hc _ _ k hk)
  · exact (defect_le hp hk hM hD hz (hb _ hp hsol.2.1) hfin).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)

end Finn.Weak
