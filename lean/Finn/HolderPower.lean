-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderRegular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! The divergence estimate in the fractional domain, proved using
Lemma 2 on the first half of the interval and Stokes smoothing on the
second. The divergence action need not be given on a common choice
of representatives at different starting times. -/

variable {K Ω : Set Plane} {T : Evolution} {a s t : ℝ} {E : Field} {v : Flow}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem power_half {τ : ℝ} (hτ : 0 < τ) :
    (τ / 2)^(-3/8:ℝ) * (τ / 2)^(-1/2:ℝ) =
      (1/2:ℝ)^(-7/8:ℝ) * τ^(-7/8:ℝ) := by
  rw [← Real.rpow_add (by positivity),show (-3/8 + -1/2:ℝ) = -7/8 by norm_num,
    show τ / 2 = (1/2) * τ by ring, Real.mul_rpow (by norm_num) hτ.le]

/-- The precise constant for the estimate X ← L⁸ of S P div is
the product of the two operator constants and 2^(7/8). -/
theorem fractional_of_window (hw : Window K T) (hc : Window.Composition K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (A : Powers (exterior K a) T a X Y) :
    Nonempty (Fractional (exterior K a) T a X Y) := by
  let Ω := exterior K a
  obtain ⟨D,hD,h₈⟩ := hw 1 one_pos 8 (by norm_num) 8 (by norm_num)
  simp only [ENNReal.ofReal_ofNat] at h₈
  have h0 : MeasurableSpeed 0 := ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  let J (s t : ℝ) F := T.divergence a 0 ((s+t)/2) s F
  have half (s t : ℝ) (hst : t-s ∈ Ioc 0 1) :
      (s+t)/2-s ∈ Ioc (0:ℝ) 1 ∧ t-(s+t)/2 ∈ Ioc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := hst
    constructor <;> constructor <;> linarith
  have step (s t : ℝ) (hst : t-s ∈ Ioc 0 1) (F : Force) (hF : MemLp F 8 (dx Ω)) :
      MemLp (J s t F) 8 (dx Ω) ∧ Solenoidal Ω (J s t F) ∧
      T.divergence a 0 t s F =ᵐ[dx Ω] T.forward a 0 t ((s+t)/2) (J s t F) ∧
      (eLpNorm (J s t F) 8 (dx Ω)).toReal ≤
        D * ((s+t)/2-s)^(-1/2:ℝ) * (tensorNorm Ω F 8).toReal := by
    obtain ⟨hi,hj⟩ := half s t hst
    have hgood : (Window.stress T).good Ω (ENNReal.ofReal 8) F := by
      rw [ENNReal.ofReal_ofNat]
      exact hF
    obtain ⟨_,hs,he⟩ := hc.2 8 (by norm_num) a ha 0 h0 s _ (sub_pos.mp hi.1) F hgood
    have hb := (h₈ a ha 0 h0 s _ hi).2 (by norm_num) F hF
    have hfin : ENNReal.ofReal (D * decay ((s+t)/2-s) 8 8 (1/2)) * tensorNorm Ω F 8 < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Window.matrix_memLp hF).eLpNorm_lt_top
    refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hb.trans_lt hfin),
      hs, he t (sub_pos.mp hj.1), ?_⟩
    refine (ENNReal.toReal_mono hfin.ne hb).trans_eq ?_
    rw [ENNReal.toReal_mul,decay,ENNReal.toReal_ofReal (mul_nonneg hD.le (Real.rpow_nonneg hi.1.le _))]
    norm_num
  have hC := A.nonneg
  refine ⟨⟨A,fun t s F => A.S (t-(s+t)/2) (J s t F), A.C * D * (1/2:ℝ)^(-7/8:ℝ),
    by positivity,?_,?_⟩⟩
  · intro s t hst F hF
    obtain ⟨hm,hs,he,_⟩ := step s t hst F hF
    exact he.trans (A.forward _ _ (half s t hst).2 _ hm hs)
  intro s t hst F hF
  obtain ⟨hm,hs,_,hb⟩ := step s t hst F hF
  have hj := (half s t hst).2
  refine (A.smoothing _ hj _ hm hs).trans
    ((mul_le_mul_of_nonneg_left hb (mul_nonneg hC (Real.rpow_nonneg hj.1.le _))).trans_eq ?_)
  rw [show t-(s+t)/2 = (t-s)/2 by ring,show (s+t)/2-s = (t-s)/2 by ring]
  calc
    _ = A.C * D * (((t-s)/2)^(-3/8:ℝ) * ((t-s)/2)^(-1/2:ℝ)) *
        (tensorNorm Ω F 8).toReal := by ring
    _ = _ := by rw [power_half hst.1]; ring

/-- Separable stronger domain, continuous inclusion into the weaker
one and its spatial embedding. Only the velocity semigroup occurs here. -/
def StokesPowers (Ω : Set Plane) (T : Evolution) (a : ℝ) : Prop :=
  ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (_ : CompleteSpace X) (_ : SecondCountableTopology X), Nonempty (Powers Ω T a X Y)

theorem domains_of_window (hw : Window K T) (hc : Window.Composition K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hp : StokesPowers (exterior K a) T a) :
    Domains (exterior K a) T a := by
  obtain ⟨X,Y,gx,sx,gy,sy,cx,tx,⟨A⟩⟩ := hp
  exact ⟨X,Y,gx,sx,gy,sy,cx,tx,fractional_of_window hw hc ha A⟩

end Finn.Holder
