-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.OneWindow
public import Finn.WindowIteration
public import Finn.YoungGains
public import Finn.RestartNorm

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestartIteration

/-- Uniform bound obtained by restarting repeatedly on a short interval
whose length depends on the coefficient, not on the initial time.
The only continuity needed is on this unit interval. -/
theorem short_to_unit {L δ : ℝ} (hL : 1 ≤ L) (hd : 0 < δ) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧ ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) → f 0 ≤ η →
      (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioc s (min 1 (s+δ)), ∀ M : ℝ,
        (∀ r ∈ Icc s t, f r ≤ M) → f t ≤ L*f s + M/4 + L*M^2) →
      ∀ t ∈ Icc (0:ℝ) 1, f t ≤ C*f 0 := by
  obtain ⟨η,C,hη,hC,h⟩ := WindowIteration.iterate_windows hd hL
  refine ⟨η,C,hη,hC,?_⟩
  intro f hc hn hi hs
  refine h f (hn 0 ⟨le_rfl,zero_le_one⟩) hi ?_
  intro s hst hb
  have hle : s ≤ min 1 (s+δ) := le_min hst.2 (le_add_of_nonneg_right hd.le)
  have hsub : Icc s (min 1 (s+δ)) ⊆ Icc 0 1 :=
    Icc_subset_Icc hst.1 (min_le_left _ _)
  refine OneWindow.short_control hle hL f (hc.mono hsub) (fun t ht => hn t (hsub ht)) hb ?_
  intro t ht M hM
  rcases ht.1.eq_or_lt with he|hl
  · subst t
    have hpos := hn s hst
    have hM₀ := hpos.trans (hM s ⟨le_rfl,le_rfl⟩)
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sq_nonneg M)]
  · exact hs s hst t ⟨hl,ht.2⟩ M hM

/-- The late regularity in this approach is local in time. There is no
upper bound on the L⁴ norm at infinity in this hypothesis. -/
def Regular (Ω : Set Plane) (w : Flow) : Prop :=
  ∃ t₀ : ℝ, (∀ t ≥ t₀, MemLp (w t) 4 (dx Ω)) ∧
    ContinuousOn (fun t => (eLpNorm (w t) 4 (dx Ω)).toReal) (Ici t₀)

/-- Transition on the two longer smoothing steps. -/
def Larger : Prop :=
  ∀ {B : ℝ}, 1 ≤ B → ∀ p q : ℝ≥0∞, (p = 4 ∧ q = 8) ∨ (p = 8 ∧ q = ⊤) →
    ∀ {τ : ℝ}, τ ∈ Icc (1/4:ℝ) 1 →
    ENNReal.ofReal (B * decay τ p.toReal q 0) ≤ ENNReal.ofReal (8*B) ∧
    (∫⁻ u in Ioo (0:ℝ) τ, ENNReal.ofReal (B * decay u p.toReal q (1/2))) ≤ ENNReal.ofReal (8*B) ∧
    (∫⁻ u in Ioo (0:ℝ) τ, ENNReal.ofReal (B * decay u (p.toReal/2) q (1/2))) ≤ ENNReal.ofReal (8*B)

def Windows (Ω : Set Plane) (w : Flow) (B t₀ : ℝ) : Prop :=
  ∀ s ≥ t₀, ∀ t : ℝ, t-s ∈ Ioc 0 1 →
    ∀ p q : ℝ≥0∞, ((p=4 ∧ q=4) ∨ (p=4 ∧ q=8) ∨ (p=8 ∧ q=⊤)) →
    ∀ M : ℝ, 0 ≤ M →
    (∀ r ∈ Ico s t, eLpNorm (w r) p (dx Ω) ≤ ENNReal.ofReal M) →
    eLpNorm (w t) q (dx Ω) ≤
      ENNReal.ofReal (B * decay (t-s) p.toReal q 0) * eLpNorm (w s) p (dx Ω) +
      (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * decay u p.toReal q (1/2))) *
        ENNReal.ofReal M +
      (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * decay u (p.toReal/2) q (1/2))) *
        ENNReal.ofReal (M^2)

theorem gain {Ω : Set Plane} {w : Flow} {B t₀ s t M : ℝ} (hB : 1 ≤ B)
    (hw : Windows Ω w B t₀) (hl : Larger) (hs : t₀ ≤ s) (ht : t-s ∈ Icc (1/4:ℝ) 1)
    {p q : ℝ≥0∞} (hpq : (p=4 ∧ q=8) ∨ (p=8 ∧ q=⊤))
    (hM : 0 ≤ M) (hb : ∀ r ∈ Ico s t, eLpNorm (w r) p (dx Ω) ≤ ENNReal.ofReal M) :
    eLpNorm (w t) q (dx Ω) ≤ ENNReal.ofReal (16*B*(M+M^2)) := by
  have ht' : 0 < t-s := lt_of_lt_of_le (by norm_num) ht.1
  obtain ⟨h0,h1,h2⟩ := hl hB p q hpq ht
  have hBs : 0 ≤ 8*B := by linarith
  have hMB := hb s ⟨le_rfl, sub_pos.mp ht'⟩
  refine (hw s hs t ⟨ht',ht.2⟩ p q (Or.inr hpq) M hM hb).trans ?_
  refine (add_le_add (add_le_add (mul_le_mul' h0 hMB) (mul_le_mul_left h1 _))
    (mul_le_mul_left h2 _)).trans ?_
  rw [← ENNReal.ofReal_mul hBs, ← ENNReal.ofReal_mul hBs,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hBs (sq_nonneg M)])

end Finn.RestartIteration
