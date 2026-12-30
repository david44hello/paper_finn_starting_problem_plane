-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HeatPairSpec
public import Finn.CurlFlow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneForce

open Vorticity
open scoped ContDiff

/-! Translate a fixed spatial test before testing each distributional
source. The majorants are independent of the translation parameter and
integrable in physical time on each bounded time interval. -/

variable {s t : ℝ} {g : Scalar} {f : ℝ → Scalar} {p : ℝ≥0∞}

abbrev time (s t : ℝ) := volume.restrict (Ioo s t)
abbrev strip (s t : ℝ) := (time s t).prod (volume : Measure Plane)

def moved (g : Scalar) (x : Plane) : Scalar := fun z => g (z+x)

theorem smooth_moved (hg : SmoothTest univ g) (x : Plane) :
    SmoothTest univ (moved g x) :=
  ⟨hg.1.comp (contDiff_id.add contDiff_const),
    hg.2.1.comp_homeomorph (Homeomorph.addRight x),subset_univ _⟩

theorem dx_moved (g : Scalar) (x : Plane) (i : Fin 2) :
    Dx i (moved g x) = moved (Dx i g) x := by
  funext z
  unfold moved Dx
  rw [fderiv_comp_add_right]

def response (f : ℝ → Scalar) (g : Scalar) (r : ℝ) (x : Plane) :=
  ∫ z, f r z * g (z+x)

/-- A common time bound controls the absolute integral for all spatial
translates, including exceptional points of the test. -/
structure Bound (s t : ℝ) (f : ℝ → Scalar) (g : Scalar) : Prop where
  joint : HeatPair.Joint s t (response f g)
  sections : ∀ x, AEStronglyMeasurable (fun r => response f g r x) (time s t)
  majorant : ∃ k : ℝ → ℝ, IntegrableOn k (Ioo s t) ∧
    ∀ᵐ r ∂time s t, ∀ x : Plane, Integrable (fun z => f r z * g (z+x)) ∧
      (∫ z, |f r z * g (z+x)|) ≤ k r

theorem joint_response (hf : AEStronglyMeasurable (Function.uncurry f) (strip s t))
    (hg : Continuous g) : HeatPair.Joint s t (response f g) := by
  let a := hf.mk (Function.uncurry f)
  have hm : Measurable (fun w : ST × Plane => a (w.1.1,w.2) * g (w.2 + w.1.2)) :=
    (hf.stronglyMeasurable_mk.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hg.measurable.comp (measurable_snd.add measurable_fst.snd))
  apply (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr
  have ht : ∀ᵐ y : ST ∂strip s t, ∀ᵐ z, f y.1 z = a (y.1,z) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hf.ae_eq_mk)
  filter_upwards [ht] with y hy
  exact integral_congr_ae (hy.mono fun _ hz => congrArg (· * g _) hz.symm)

private theorem point {a b : ℝ} (hp : 2 ≤ p) (hf : p ≠ ⊤) :
    |a * b| ≤ ‖a‖ ^ p.toReal + (|b| + |b| ^ 2) := by
  rw [abs_mul, Real.norm_eq_abs]
  rcases le_total |a| 1 with h|h
  · exact (mul_le_of_le_one_left (abs_nonneg _) h).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity)))
  · have h₂ := ENNReal.toReal_mono hf hp
    rw [ENNReal.toReal_ofNat] at h₂
    have he : |a|^2 ≤ |a| ^ p.toReal := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le h h₂
    nlinarith [sq_nonneg (|a| - |b|), abs_nonneg b]

theorem bound (hf : MemLp (Function.uncurry f) p (strip s t)) (hp : 2 ≤ p)
    (hfin : p ≠ ⊤) (hg : SmoothTest univ g) : Bound s t f g := by
  have hj := hf.aestronglyMeasurable
  refine ⟨joint_response hj hg.1.continuous,fun x => ?_,?_⟩
  · exact (hj.mul ((hg.1.continuous.comp
      (continuous_snd.add continuous_const)).aestronglyMeasurable)).integral_prod_right'
  have hp0 := (zero_lt_two.trans_le hp).ne'
  have hi := hf.integrable_norm_rpow hp0 hfin
  let b : Scalar := fun y => |g y| + |g y| ^ 2
  have hb : Integrable b :=
    (hg.1.continuous.abs.add (hg.1.continuous.abs.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hg.2.1.isCompact fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy])
  refine ⟨fun r => (∫ z, ‖f r z‖ ^ p.toReal) + ∫ y, b y,
    hi.integral_prod_left.add integrableOn_const,?_⟩
  filter_upwards [hi.prod_right_ae, hj.prodMk_left] with r hr hm x
  have hx := (measurePreserving_add_right volume x).integrable_comp_of_integrable hb
  have hm' : AEStronglyMeasurable (fun z => f r z * g (z+x)) volume :=
    hm.mul (hg.1.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have he : ∀ z : Plane, |f r z * g (z+x)| ≤ ‖f r z‖ ^ p.toReal + b (z+x) :=
    fun _ => point hp hfin
  have hu : Integrable (fun z => f r z * g (z+x)) :=
    (hr.add hx).mono' hm' (ae_of_all _ he)
  refine ⟨hu,(integral_mono hu.abs (hr.add hx) he).trans_eq ?_⟩
  erw [integral_add hr hx]
  exact congrArg (_ + ·) (integral_add_right_eq_self b x)

end Finn.PlaneForce
