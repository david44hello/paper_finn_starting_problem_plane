-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ContinuationNorm

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation.Local

variable {Ω : Set Plane} {s t b : ℝ} {x y v : Flow} {R : Flow → Flow}

/-- The entire response difference is small on a short interval once
the two trial fields agree on the past. -/
def Lipschitz (Ω : Set Plane) (R : Flow → Flow) (v : Flow) (C : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s < t → ∀ x y, Loc Ω x → Loc Ω y → EqTo Ω s x y →
    size Ω 0 t (R x - R y) ≤
      C * (size Ω s t v + size Ω s t x + size Ω s t y) * size Ω s t (x-y)

theorem lipschitz (hv : Loc Ω v) (hc : Control Ω v R) :
    ∃ C, 0 < C ∧ Lipschitz Ω R v C := by
  obtain ⟨C,hC,h⟩ := hc
  refine ⟨C,hC,?_⟩
  intro s t hs ht x y hx hy he
  have h₁ := (finite hv hs t).ne
  have h₂ := (finite hx hs t).ne
  have h₃ := (finite hy hs t).ne
  have h₄ := (finite (sub hx hy) hs t).ne
  have h₅ := ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩
  have h₆ := ENNReal.add_ne_top.mpr ⟨h₅,h₃⟩
  have hb := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₆) h₄)
    (h s t hs ht x y hx hy he)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_add h₅ h₃, ENNReal.toReal_add h₁ h₂] at hb
  exact hb

theorem earlier (ht : EqTo Ω t x y) (hs : s ≤ t) : EqTo Ω s x y :=
  ae_mono (measure_mono le_rfl hs) ht

theorem origin (Ω : Set Plane) (x y : Flow) : EqTo Ω 0 x y := by
  simp [EqTo,slab, Filter.EventuallyEq]

theorem diff_size {x' y' : Flow} (hx : EqTo Ω t x x') (hy : EqTo Ω t y y') :
    size Ω 0 t (x-y) = size Ω 0 t (x'-y') :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae (hx.sub hy))

theorem shrink {C : ℝ} (hC : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b c : ℝ, a ≤ r → b ≤ r → c ≤ r → C * (a+b+c) ≤ 1/4 := by
  refine ⟨1/(12*C), by positivity, ?_⟩
  intro a b c ha hb hc
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) hC.le).trans_eq ?_
  field_simp
  ring

/-- Continuous induction on the right endpoint gives uniqueness of
all finite prefix solutions. No uniform lower bound on the length of
a contraction interval is required. -/
theorem unique (hv : Loc Ω v) (hc : Control Ω v R) : Unique Ω R := by
  obtain ⟨C,hC,hL⟩ := lipschitz hv hc
  obtain ⟨r,hr,hs⟩ := shrink hC
  intro T hT x y hx hy
  let S := {t | EqTo Ω t x y}
  have hxy := sub hx.1 hy.1
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    have h := (continuous_size hxy le_rfl).mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self)
    have he : S = (fun t => size Ω 0 t (x-y) ^ 4) ⁻¹' {0} := by
      ext t
      simp only [S, mem_ofPred_eq,mem_preimage,mem_singleton_iff,
        pow_eq_zero_iff (by decide : (4:ℕ) ≠ 0),zero_iff hx.1 hy.1]
    rw [he,inter_comm]
    exact h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hstep : ∀ s ∈ S ∩ Ico 0 T, ∀ b ∈ Ioi s, (S ∩ Ioc s b).Nonempty := by
    rintro s ⟨he,hs₀,hsT⟩ b hb
    have hevt : ∀ᶠ t in 𝓝[>] s, s < t ∧ t < T ∧ t < b := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsT),
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show s < b from hb))] with t h₁ h₂ h₃
      exact ⟨h₁,h₂,h₃⟩
    obtain ⟨t,hx',hy',hv',hst,htT,htb⟩ := ((small hx.1 hs₀ hr).and
      ((small hy.1 hs₀ hr).and ((small hv hs₀ hr).and hevt))).exists
    refine ⟨t,(zero_iff hx.1 hy.1 t).mp ?_,hst,htb.le⟩
    have ha := hL s t hs₀ hst x y hx.1 hy.1 he
    rw [← diff_size (earlier hx.2 htT.le) (earlier hy.2 htT.le)] at ha
    have h := ha.trans ((mul_le_mul_of_nonneg_right
      (hs _ _ _ hv'.le hx'.le hy'.le) nonneg).trans
        (mul_le_mul_of_nonneg_left (size_mono hxy hs₀ le_rfl) (by norm_num)))
    linarith only [h, show 0 ≤ size Ω 0 t (x-y) from nonneg]
  exact hclosed.Icc_subset_of_forall_exists_gt (origin Ω x y) hstep ⟨hT.le,le_rfl⟩

end Finn.Continuation.Local
