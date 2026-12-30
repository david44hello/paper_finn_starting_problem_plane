-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildExistence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

open EnergyTest

/-! A measure-forced variation of constants principle. At s we keep
only the impulses born strictly after s. Subtracting their integral
produces an ordinary L²-forced solution having the same value at s. -/

variable {K Ω : Set Plane} {T : Evolution} {h : Speed} {e g : Field}
  {U : ℝ → Flow} {D : ℝ → Stress} {a s t : ℝ} {μ : Measure ℝ}
  {z b : Flow} {F : Stress}

def Formula (Ω : Set Plane) (T : Evolution) (a : ℝ) (h : Speed) (μ : Measure ℝ)
    (z b : Flow) (F : Stress) (e : Field) (s t : ℝ) (g : Field) : Prop :=
  let f := fun r => pairing Ω (T.divergence a h t r (F r) + T.projected a h t r (b r)) g
  let q := fun r => pairing Ω (T.projected a h t r e) g
  IntegrableOn f (Ioo s t) ∧ IntegrableOn q (Ioo s t) μ ∧
    pairing Ω (z t) g = pairing Ω (T.forward a h t s (z s)) g +
      (∫ r in Ioo s t, f r) + ∫ r in Ioo s t, q r ∂μ

theorem pairing_eq_of_ae {f f' : Field} (hf : f =ᵐ[dx Ω] f') (g : Field) :
    pairing Ω f g = pairing Ω f' g :=
  integral_congr_ae (hf.mono fun y hy => congrArg (fun u => inner ℝ u (g y)) hy)

theorem Kernel.terminal [IsFiniteMeasure μ] (hu : Kernel Ω h e U D) (he : MemLp e 2 (dx Ω))
    (hμ : μ univ ≤ 1) (hs : 0 ≤ s) (hg : MemLp g 2 (dx Ω))
    (hp : ∀ r ≥ 0, ∀ t > r, U r t =ᵐ[dx Ω] T.projected a h t r e) (t : ℝ) :
    IntegrableOn (fun r => pairing Ω (T.projected a h t r e) g) (Ioo s t) μ ∧
      pairing Ω (response (μ.restrict (Ioi s)) U t) g =
        ∫ r in Ioo s t, pairing Ω (T.projected a h t r e) g ∂μ := by
  have hb : (μ.restrict (Ioi s)) univ ≤ 1 := (Measure.restrict_le_self _).trans hμ
  let q := fun r => pairing Ω (U r t) g
  obtain ⟨hi,heq⟩ := hu.pairing_response he hb hg t
  have hc : q =ᵐ[μ.restrict (Ioo s t)] fun r => pairing Ω (T.projected a h t r e) g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact pairing_eq_of_ae (hp r (hs.trans hr.1.le) t hr.2) g
  have hi' : IntegrableOn q (Ioi s) μ := hi
  refine ⟨(hi'.mono_set Ioo_subset_Ioi_self).congr hc, heq.trans ?_⟩
  have hf : (∫ r in Iio t, q r ∂μ.restrict (Ioi s)) = ∫ r in Ioi s, q r ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    simp [q, hu.causal r t (le_of_not_gt hr), pairing]
  rw [Measure.restrict_restrict measurableSet_Iio, inter_comm,
    show Ioi s ∩ Iio t = Ioo s t from rfl] at hf
  exact hf.symm.trans (integral_congr_ae hc)

private theorem jump_after {φ : Flow} (hφ : Test Ω (Ioo s t) φ) (μ : Measure ℝ) (e : Field) :
    jump Ω (μ.restrict (Ioi s)) e φ = jump Ω μ e φ := by
  unfold jump
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  have hz : r ∉ Ioo s t := fun h => hr h.1
  simp [(MildWeak.smooth_of_test hφ).probe.zero hz,pairing]

/-- A single spatial load e integrated against any atomless
subprobability. This theorem does not require e to be a lift. -/
theorem variation [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hm : RestartNorm.LinearMild K T) (hp : Projected K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hc : Continuous h)
    (hμ : μ univ ≤ 1) (hs : 0 ≤ s) (hst : s < t)
    (hz : Regular (exterior K a) z) (he : MemLp e 2 (dx (exterior K a)))
    (hb : MemLp (Function.uncurry b) 2 (cylinder (exterior K a) t))
    (hF : MemLp (Function.uncurry F) 2 (cylinder (exterior K a) t))
    (hw : ∀ φ, Test (exterior K a) (Ioi 0) φ →
      Work (exterior K a) (density h z b F φ) (jump (exterior K a) μ e φ))
    (hg : SmoothTest (exterior K a) g) :
    Formula (exterior K a) T a h μ z b F e s t g := by
  let Ω := exterior K a
  obtain ⟨U,D,hu,huT⟩ := hp a ha h hc hh e he
  let ν := μ.restrict (Ioi s)
  let W := response ν U
  have hn : ν univ ≤ 1 := (Measure.restrict_le_self _).trans hμ
  have hns : ∀ᵐ r ∂ν, s ≤ r := (ae_restrict_mem measurableSet_Ioi).mono fun _ hr => le_of_lt hr
  have hn₀ := hns.mono fun _ hr => hs.trans hr
  have hW : Regular Ω W := hu.regular he hn hn₀
  have hs₀ : W s = 0 := hu.response_zero hns le_rfl
  have ht := hs.trans_lt hst
  obtain ⟨G,hG⟩ := (hz.sub hW).admissible ht
  have hreg (φ : Flow) (hφ : Test Ω (Ioo s t) φ) :
      Work Ω (density h (z - W) b F φ) 0 := by
    have hφ' : Test Ω (Ioi 0) φ :=
      ⟨hφ.1,hφ.2.1,hφ.2.2.1.trans (prod_mono_left
        (fun _ hr => hs.trans_lt hr.1)),hφ.2.2.2⟩
    have hsub := (hw φ hφ').sub (hu.work he hn hc hn₀ φ hφ')
    rw [density_diff]
    have hJ : jump (exterior K a) ν e φ = jump (exterior K a) μ e φ := jump_after hφ μ e
    rw [hJ, sub_self] at hsub
    exact hsub
  obtain ⟨hi,hi'⟩ := hm a ha h hh s t hs hst (z-W) b F G hG hb hF hreg g hg
  have hg' : MemLp g 2 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  obtain ⟨hj,hj'⟩ := hu.terminal he hμ hs hg' huT t
  refine ⟨hi,hj,?_⟩
  have heq : pairing Ω ((z-W) t) g = pairing Ω (z t) g - pairing Ω (W t) g := by
    simp only [pairing,Pi.sub_apply,inner_sub_left]
    exact integral_sub (Tested.integrable_inner (hz.weak.1 _ ht.le) hg')
      (Tested.integrable_inner (hW.weak.1 _ ht.le) hg')
  rw [heq,Pi.sub_apply,hs₀,sub_zero] at hi'
  rw [← hj']
  exact sub_eq_iff_eq_add.mp hi'

end Finn.LiftMild
