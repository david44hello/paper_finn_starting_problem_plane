-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FullSchur
public import Finn.SpaceYoung
public import Finn.KernelSpace
public import Finn.YoungWeighted

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.KernelSpace

open SpaceYoung

def sectionNorm (f : Profile) (x : ℝ) := two (fun t y => f (x,t,y))

theorem measurable_sectionNorm {f : Profile} (hf : Measurable f) : Measurable (sectionNorm f) := by
  unfold sectionNorm two
  refine Measurable.pow_const ?_ _
  apply Measurable.lintegral_prod_right
  apply Measurable.lintegral_prod_right
  exact (hf.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))).pow_const (2:ℕ)

theorem mass_eq (f : Profile) : (∫⁻ x, sectionNorm f x ^ 2) = mass f := by
  unfold mass sectionNorm two
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.rpow_two, one_div, ENNReal.rpow_inv_rpow (by norm_num)]

/-- Variable longitudinal coordinate, followed by transverse and temporal
convolution. All integrals are nonnegative and may initially be infinite. -/
def cross (w : ℝ → ℝ → ℝ≥0∞) (k : ℝ → ℝ → ℝ → ℝ≥0∞)
    (f : Profile) (x z : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  w x p.2 * ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ b : ℝ, k (x-z) τ (p.2-b) * f (z,p.1-τ,b)

theorem measurable_inner {f : Profile} (hf : Measurable f)
    (k : ℝ → ℝ → ℝ → ℝ≥0∞) (hk : Measurable (fun p : ℝ × ℝ × ℝ => k p.1 p.2.1 p.2.2))
    (x : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ =>
      ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ b : ℝ, k (x-q.1) τ (q.2.2-b) * f (q.1,q.2.1-τ,b)) := by
  apply Measurable.lintegral_prod_right
  apply Measurable.lintegral_prod_right
  exact (hk.comp ((measurable_const.sub measurable_fst.fst.fst).prodMk
    (measurable_fst.snd.prodMk (measurable_fst.fst.snd.snd.sub measurable_snd)))).mul
    (hf.comp (measurable_fst.fst.fst.prodMk
      ((measurable_fst.fst.snd.fst.sub measurable_fst.snd).prodMk measurable_snd)))

def convolution (w : ℝ → ℝ → ℝ≥0∞) (k : ℝ → ℝ → ℝ → ℝ≥0∞) (f : Profile) :
    Profile := fun (x,t,y) =>
  w x y * ∫⁻ z : ℝ, ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ b : ℝ, k (x-z) τ (y-b) * f (z,t-τ,b)

theorem apply_young {f : Profile} (hf : Measurable f)
    (w : ℝ → ℝ → ℝ≥0∞) (k : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hw : Measurable (Function.uncurry w))
    (hk : Measurable (fun p : ℝ × ℝ × ℝ => k p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : ∀ x z : ℝ, x ≠ 0 → x ≠ z →
      (∫⁻ y : ℝ, w x y ^ 4) ^ (1/4:ℝ) *
      (∫⁻ τ in Ioi (0:ℝ), (∫⁻ y : ℝ, k (x-z) τ y ^ (4/3:ℝ)) ^ (3/4:ℝ)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (Schur.hardyKernel (x,z))) :
    ∀ᵐ x : ℝ, sectionNorm (convolution w k f) x ≤
      ENNReal.ofReal C * ∫⁻ z : ℝ, ENNReal.ofReal (Schur.hardyKernel (x,z)) * sectionNorm f z := by
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  have hinner := measurable_inner hf k hk x
  have hcross : Measurable (Function.uncurry (cross w k f x)) :=
    (hw.comp (measurable_const.prodMk measurable_snd.snd)).mul hinner
  calc
    _ = two (fun t y => ∫⁻ z : ℝ, cross w k f x z (t,y)) := by
      unfold sectionNorm
      congr 1
      funext t y
      exact (lintegral_const_mul (μ := volume) (w x y) (hinner.comp
        (measurable_id.prodMk (measurable_const (a := (t,y)))))).symm
    _ ≤ ∫⁻ z : ℝ, two (fun t y => cross w k f x z (t,y)) :=
      two_integral_le volume _ hcross
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [volume.ae_ne x] with z hz
      rw [← mul_assoc]
      exact (time_young YoungWeighted.weighted (w x) (k (x-z)) (fun t y => f (z,t,y))
        hw.of_uncurry_left (hk.comp (measurable_const.prodMk measurable_id))
        (hf.comp (measurable_const.prodMk measurable_id))).trans
          (mul_le_mul_left (hC x z hx (Ne.symm hz)) _)

end Finn.KernelSpace
