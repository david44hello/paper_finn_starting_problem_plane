-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ReverseFlowStokes
public import Finn.HolderTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ReverseFlow

open EnergyTest
open AnnulusBuild (zero_speed)

/-! Compare the two Duhamel formulas on a fixed time window. At high
input exponent the given operator formula takes the drift in divergence
form. This permits a direct identification of the velocity without a
pointwise interpretation of its weak derivatives. -/

variable {K : Set Plane} {T : Evolution} {Q : Window.Projection}
  {a s t τ : ℝ} {h : Speed} {f g : Field} {u : Flow} {F : Force}

/-- The portion of weak-to-mild used here concerns only the Stokes
problem on a fixed domain, with an arbitrary L² stress. -/
def StokesMild (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ τ > 0, ∀ u : Flow, ∀ D : Stress,
    let Ω := exterior K a
    (∃ G, Admissible Ω τ u G) → MemLp (Function.uncurry D) 2 (cylinder Ω τ) →
    Forced Ω τ 0 u 0 D → ∀ f : Field, SmoothTest Ω f →
    let k := fun s => pairing Ω (T.divergence a 0 τ s (D s)) f
    IntegrableOn k (Ioo 0 τ) ∧
    pairing Ω (u τ) f = pairing Ω (T.forward a 0 τ 0 (u 0)) f + ∫ s in Ioo 0 τ, k s

private theorem projected_zero (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hl : Tested.ProjectionLaws K T Q) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hst : s < t) :
    T.projected a 0 t s 0 =ᵐ[dx (exterior K a)] 0 := by
  refine ((hl a ha 0 zero_speed s t hst).2 0 MemLp.zero).trans ?_
  obtain ⟨_,_,hp⟩ := hq 2 (by norm_num)
  obtain ⟨hm,hsol,hb⟩ := hp a ha 0 MemLp.zero
  obtain ⟨_,_,H⟩ := hw (t-s) (sub_pos.mpr hst) 2 (by norm_num) _ le_rfl
  have h := ((H a ha 0 zero_speed s t ⟨sub_pos.mpr hst,le_rfl⟩).1 _ hm hsol).1
  apply (eLpNorm_eq_zero_iff (by norm_num : ENNReal.ofReal 2 ≠ 0)).mp
  exact nonpos_iff_eq_zero.mp (h.trans ((mul_le_mul_right hb _).trans (by simp)))

theorem stokesMild (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hl : Tested.ProjectionLaws K T Q) (hm : RestartNorm.LinearMild K T) : StokesMild K T := by
  rintro a ha τ hτ u D Ω ⟨G,hG⟩ hD hu f hf
  obtain ⟨hi,he⟩ := hm a ha 0 zero_speed 0 τ le_rfl hτ u 0 D G hG MemLp.zero hD hu f hf
  have eq : (fun s => pairing Ω (T.divergence a 0 τ s (D s) + T.projected a 0 τ s 0) f)
      =ᵐ[volume.restrict (Ioo 0 τ)] fun s => pairing Ω (T.divergence a 0 τ s (D s)) f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply integral_congr_ae
    filter_upwards [projected_zero hw hq hl ha hs.2] with y hy
    simp [hy]
  exact ⟨hi.congr eq,he.trans (congrArg (_ + ·) (integral_congr_ae eq))⟩

/-- Move a scalar multiplier through the divergence evolution at the
level of pairings. This uses duality, with no pointwise linearity law. -/
theorem divergence_smul (hw : Window K T) (hd : Window.Duality K T Q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hst : s < τ)
    (hF : MemLp F 2 (dx (exterior K a))) (hf : MemLp f 2 (dx (exterior K a))) (c : ℝ) :
    pairing (exterior K a) (T.divergence a 0 τ s (c • F)) f =
      c * pairing (exterior K a) (T.divergence a 0 τ s F) f := by
  have hd' := (hd a ha 0 zero_speed s τ hst 2 le_rfl 2 le_rfl f
    (by norm_num [Real.conjExponent]; exact hf)).2
  rw [ENNReal.ofReal_ofNat] at hd'
  have hi {J : Force} (hJ : MemLp J 2 (dx (exterior K a))) :=
    Tested.integrable_inner (Tested.divergence_mem hw ha zero_speed hst hJ) hf
  rw [hd' _ (hF.const_smul c) (hi (hF.const_smul c)), hd' _ hF (hi hF)]
  simp only [Pi.smul_apply, pair, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul,
    mul_neg]

def path (T : Evolution) (a : ℝ) (h : Speed) (t : ℝ) (g : Field) : Flow :=
  fun s => T.adjoint a h t (t-s) g

/-- The positive sign comes from moving the reversed drift to the
right side. The other column is zero. -/
def load (h : Speed) (t : ℝ) (v : Flow) : Stress :=
  fun s => h (t-s) • Window.column (v s)

theorem path_two (hw : Window K T) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (t : ℝ) (hg : Datum (exterior K a) g) (hs : 0 < s) :
    MemLp (path T a h t g s) 2 (dx (exterior K a)) :=
  (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh (sub_lt_self t hs) hg.1 hg.2).2

private theorem reflect (k : ℝ → ℝ) (hτ : 0 < τ) :
    (∫ s in Ioo 0 τ, k s) = ∫ u in Ioo 0 τ, k (τ-u) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hτ.le, ← intervalIntegral.integral_of_le hτ.le,
    intervalIntegral.integral_comp_sub_left k, sub_self, sub_zero]

/-- All positive lags and arbitrary compact smooth observations, including
observations that need not be solenoidal. -/
theorem path_formula (hw : Window K T) (hd : Window.Duality K T Q)
    (hF : Window.Formulas K T Q) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (t : ℝ) (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0)
    (hτ : 0 < τ) (hf : SmoothTest (exterior K a) f) :
    let Ω := exterior K a
    let v := path T a h t g
    pairing Ω (v τ) f = pairing Ω (T.forward a 0 τ 0 g) f +
      ∫ s in Ioo 0 τ, pairing Ω (T.divergence a 0 τ s (load h t v s)) f := by
  let Ω := exterior K a
  have hg' := Geometry.datum_of_smoothTest hg hdiv
  have hf' (p : ℝ≥0∞) : MemLp f p (dx Ω) :=
    (hf.1.continuous.memLp_of_hasCompactSupport (μ := volume) hf.2.1).restrict _
  have h₄ : MemLp g 4 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  have H := (hF true a ha h hh (-t) τ hτ 4 (by norm_num) g
    ⟨by simpa using h₄,hg'.2⟩).2 (by norm_num)
  have e (x : ℝ) : -(-t+x) = t-x := by ring
  simp only [Window.flow, Window.signedSpeed, ↓reduceIte, neg_neg, e] at H
  have eq := (H f (hf' 1) (Tested.integrable_inner (path_two hw ha hh t hg' hτ) (hf' 2))).2
  dsimp only
  rw [reflect _ hτ]
  refine eq.trans ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hv := path_two hw ha hh t hg' (sub_pos.mpr hx.2)
  have hcol := (Window.column_size _ _ _ hv).1
  rw [load, divergence_smul hw hd ha (sub_lt_self τ hx.1) hcol (hf' 2)]
  simp only [path, show -(-t+τ-x) = t-(τ-x) by ring]

private theorem divergence_congr (hw : Window K T) (hd : Window.Duality K T Q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hst : s < τ) {D : Force}
    (hF : MemLp F 2 (dx (exterior K a))) (he : F =ᵐ[dx (exterior K a)] D)
    (hf : MemLp f 2 (dx (exterior K a))) :
    pairing (exterior K a) (T.divergence a 0 τ s F) f =
      pairing (exterior K a) (T.divergence a 0 τ s D) f := by
  have H := (hd a ha 0 zero_speed s τ hst 2 le_rfl 2 le_rfl f
    (by norm_num [Real.conjExponent]; exact hf)).2
  rw [ENNReal.ofReal_ofNat] at H
  have hi {J : Force} (hJ : MemLp J 2 (dx (exterior K a))) :=
    Tested.integrable_inner (Tested.divergence_mem hw ha zero_speed hst hJ) hf
  rw [H _ hF (hi hF), H _ (hF.ae_eq he) (hi (hF.ae_eq he))]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

/-- The very same energy solution agrees in L² at every positive time
with the specified adjoint. The stress may use any measurable version
of the spatial classes of the given adjoint. -/
theorem identify (ho : IsOpen (exterior K a)) (hw : Window K T) (hd : Window.Duality K T Q)
    (hF : Window.Formulas K T Q) (hm : StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (t : ℝ)
    (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0)
    {v : Flow} (hsame : Same (exterior K a) (path T a h t g) v)
    (hu : u 0 = g) (hτ : 0 < τ)
    (had : ∃ G, Admissible (exterior K a) τ u G)
    (hl : MemLp (Function.uncurry (load h t v)) 2 (cylinder (exterior K a) τ))
    (he : Forced (exterior K a) τ 0 u 0 (load h t v)) :
    u τ =ᵐ[dx (exterior K a)] path T a h t g τ := by
  have : IsLocallyFiniteMeasure (dx (exterior K a)) := by unfold dx; infer_instance
  have hv := path_two hw ha hh t (Geometry.datum_of_smoothTest hg hdiv) hτ
  have hu' := had.choose_spec.mem (right_mem_Icc.mpr hτ.le)
  apply Holder.ae_of_tests ho (hu'.locallyIntegrable (by norm_num)) (hv.locallyIntegrable (by norm_num))
  intro f hf
  have H := (hm a ha τ hτ u _ had hl he f hf).2
  rw [hu] at H
  refine H.trans (Eq.trans ?_ (path_formula hw hd hF ha hh t hg hdiv hτ hf).symm)
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h₂ := path_two hw ha hh t (Geometry.datum_of_smoothTest hg hdiv) hs.1
  have hcol := (Window.column_size _ _ _ h₂).1.const_smul (h (t-s))
  symm
  refine divergence_congr hw hd ha hs.2 hcol ?_
    ((hf.1.continuous.memLp_of_hasCompactSupport (μ := volume) hf.2.1).restrict _)
  filter_upwards [hsame s hs.1.le] with y hy
  simp only [load, Pi.smul_apply, Window.column, hy]

end Finn.ReverseFlow
