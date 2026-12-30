-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! Fix q = 8, θ = 3/8 and θ' = 1/4. We use the stronger graph norm
even on the short source interval. Thus both the integral and the
semigroup increment have the same time exponent 1/8. -/

variable {K Ω : Set Plane} {T : Evolution} {a s t : ℝ} {E : Field} {v : Flow}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The classical estimates for the two fractional domains on a fixed
exterior. X models D((1+A)^(3/8)), Y models D((1+A)^(1/4)), with A the
Stokes operator in L⁸. The identities specify the same Stokes operators as
the tested evolution. These inputs involve no trajectory or time integral. -/
structure Powers (Ω : Set Plane) (T : Evolution) (a : ℝ)
    (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  view : View Ω Y
  j : X →L[ℝ] Y
  inj : Function.Injective j
  S : ℝ → Field → X
  C : ℝ
  nonneg : 0 ≤ C
  forward : ∀ s t, t-s ∈ Ioc 0 1 → ∀ f, MemLp f 8 (dx Ω) → Solenoidal Ω f →
    T.forward a 0 t s f =ᵐ[dx Ω] view.field (j (S (t-s) f))
  smoothing : ∀ τ ∈ Ioc (0:ℝ) 1, ∀ f, MemLp f 8 (dx Ω) → Solenoidal Ω f →
    ‖S τ f‖ ≤ C * τ ^ (-3/8:ℝ) * (eLpNorm f 8 (dx Ω)).toReal
  increment : ∀ τ ∈ Ioc (0:ℝ) 1, ∀ w : X, ∀ f,
    f =ᵐ[dx Ω] view.field (j w) →
    ‖j (S τ f) - j w‖ ≤ C * τ ^ (1/8:ℝ) * ‖w‖

/-- The extra divergence estimate follows from Powers by splitting
the window at its midpoint, as shown in HolderPower. -/
structure Fractional (Ω : Set Plane) (T : Evolution) (a : ℝ)
    (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] extends Powers Ω T a X Y where
  div : ℝ → ℝ → Force → X
  B : ℝ
  bnonneg : 0 ≤ B
  divergence : ∀ s t, t-s ∈ Ioc 0 1 → ∀ F, MemLp F 8 (dx Ω) →
    T.divergence a 0 t s F =ᵐ[dx Ω] view.field (j (div t s F))
  stress : ∀ s t, t-s ∈ Ioc 0 1 → ∀ F, MemLp F 8 (dx Ω) →
    ‖div t s F‖ ≤ B * (t-s) ^ (-7/8:ℝ) * (tensorNorm Ω F 8).toReal

/-- One projected vector, supplied by the existing projection laws. -/
structure Load (Ω : Set Plane) (T : Evolution) (a : ℝ) (E : Field) where
  f : Field
  mem : MemLp f 8 (dx Ω)
  sol : Solenoidal Ω f
  projected : ∀ s t, s < t → T.projected a 0 t s (Dx 0 E - lap E) =ᵐ[dx Ω] T.forward a 0 t s f

theorem load {P : Window.Projection} (hp : Window.Helmholtz K P)
    (hid : Smoothing.Projected K T P) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hE : Lift E) :
    Nonempty (Load (exterior K a) T a E) := by
  obtain ⟨_,_,hP⟩ := hp 8 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hP
  obtain ⟨hm,hs,_⟩ := hP a ha _ (Difference.lift_source_memLp hE _)
  have hb : MeasurableSpeed 0 := ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  exact ⟨⟨_,hm,hs,fun s t hst => hid a ha 0 hb s t hst _ (Difference.lift_source_memLp hE 2)⟩⟩

theorem Data.mem (d : Data Ω E v 8) (hs : 2 ≤ s) : MemLp (v s + E) 8 (dx Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((d.z s hs).trans_lt d.zfin)

namespace Fractional

variable (A : Fractional Ω T a X Y) (p : Load Ω T a E) (d : Data Ω E v 8)

/-- The actual graph-valued integrand with the full signed G tensor. -/
def rhs (v : Flow) (t r : ℝ) : X := A.div t r (G E (v r)) + A.S (t-r) p.f

def mass : ℝ := A.B * d.U.toReal + A.C * (eLpNorm p.f 8 (dx Ω)).toReal

theorem mass_nonneg : 0 ≤ A.mass p d :=
  add_nonneg (mul_nonneg A.bnonneg ENNReal.toReal_nonneg)
    (mul_nonneg A.nonneg ENNReal.toReal_nonneg)

theorem rhs_bound (hs : 2 ≤ s) (hst : t-s ∈ Ioc 0 1) :
    ‖A.rhs p v t s‖ ≤ (t-s)^(-7/8:ℝ) * A.mass p d := by
  obtain ⟨hm,hb⟩ := d.stress s hs
  have hτ : 0 < t-s := hst.1
  have hC := A.nonneg
  have hB := A.bnonneg
  have hd := (A.stress s t hst _ hm).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono d.ufin.ne hb) (by positivity))
  have hf := (A.smoothing _ hst p.f p.mem p.sol).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hτ hst.2 (by norm_num : (-7/8:ℝ) ≤ -3/8)) hC)
      ENNReal.toReal_nonneg)
  refine (norm_add_le _ _).trans ((add_le_add hd hf).trans_eq ?_)
  unfold mass
  ring

include d in
theorem rhs_ae (hs : 2 ≤ s) (hst : t-s ∈ Ioc 0 1) :
    source T a 0 E (fun r => G E (v r)) t s =ᵐ[dx Ω] A.view.field (A.j (A.rhs p v t s)) := by
  have hd := A.divergence s t hst _ (d.stress s hs).1
  have hf := (p.projected s t (sub_pos.mp hst.1)).trans (A.forward s t hst p.f p.mem p.sol)
  filter_upwards [hd, hf] with y hy hz
  simp only [source,Pi.add_apply,hy,hz,rhs,map_add,View.field]

variable [CompleteSpace X] [SecondCountableTopology X]

include d in
/-- The scalar time integrands determine a measurable graph-valued
integrand. No regularity of arbitrary interior representatives is needed. -/
theorem rhs_meas (ho : IsOpen Ω) (hm : StokesMild Ω T a E v) (hs : 2 ≤ s)
    (hst : t-s ∈ Ioc 0 1) :
    AEStronglyMeasurable (A.rhs p v t) (volume.restrict (Ioo s t)) := by
  apply A.view.strongly ho A.j A.inj
  intro g hg
  refine (hm s (by linarith) t hst g hg).1.aestronglyMeasurable.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact pairing_congr _ (A.rhs_ae p d (hs.trans hr.1.le) (Smoothing.lag hst hr))

/-- Integration in X, including finiteness before using the Bochner integral. -/
theorem rhs_integral (ho : IsOpen Ω) (hm : StokesMild Ω T a E v)
    (hs : 2 ≤ s) (hst : t-s ∈ Ioc 0 1) :
    IntegrableOn (A.rhs p v t) (Ioo s t) ∧
    ‖∫ r in Ioo s t, A.rhs p v t r‖ ≤ 8 * A.mass p d * (t-s)^(1/8:ℝ) := by
  have hτ : 0 < t-s := hst.1
  have hC := A.mass_nonneg p d
  have hb : (∫⁻ r in Ioo s t, ‖A.rhs p v t r‖ₑ) ≤
      ENNReal.ofReal (8 * A.mass p d * (t-s)^(1/8:ℝ)) := by
    refine (lintegral_mono_ae (g := fun r => ENNReal.ofReal ((t-r)^(-7/8:ℝ)) *
      ENNReal.ofReal (A.mass p d)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [← ofReal_norm, ← ENNReal.ofReal_mul' hC]
      exact ENNReal.ofReal_le_ofReal (A.rhs_bound p d (hs.trans hr.1.le) (Smoothing.lag hst hr))
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lag_integral (sub_pos.mp hτ) (by norm_num), ← ENNReal.ofReal_mul' hC,
      show (-7/8+1:ℝ) = 1/8 by norm_num]
    congr 1
    ring
  refine ⟨⟨A.rhs_meas p d ho hm hs hst,
    hasFiniteIntegral_iff_eNorm.mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans hb

end Fractional
end Finn.Holder
