-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneProjectedCurl
public import Finn.PlaneEnergy
public import Finn.DirichletParts
public import Finn.PlaneGradient
public import Finn.HeatBalanceProof
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneHelmholtz

open Vorticity PlaneBase PlaneEnergy Representation.Oseen Adjoint Extension
variable {τ : ℝ} {F : Force} {u v : Field} {g : Scalar}

def transport (τ : ℝ) (d : Plane) (u : Field) : Field :=
  fun y => Extension.heat u τ (y-d)

def heatDiv (τ : ℝ) (d : Plane) (F : Force) : Field :=
  fun y => ∑ j, Dx j (transport τ d (fun z => F z j)) y

private theorem abs_heat (ht : 0 < τ) (d : Plane) (hu : MemLp u 2 volume) :
    Absolute volume (fun y z => heatDensity τ (y-z-d) • u z) := by
  have hk : Integrable (heatDensity τ) :=
    Integrable.of_integral_ne_zero ((integral_heatDensity ht).trans_ne one_ne_zero)
  have hm : Continuous (fun p : Plane × Plane => heatDensity τ (p.1-p.2-d)) :=
    (continuous_heatDensity τ).comp ((continuous_fst.sub continuous_snd).sub continuous_const)
  refine ⟨hm.aestronglyMeasurable.smul hu.aestronglyMeasurable.comp_snd, ?_⟩
  simp only [eNorm_smul]
  refine (young_flip hk.aestronglyMeasurable.eNorm hu.aestronglyMeasurable.eNorm d).trans_lt
    (ENNReal.mul_lt_top (hasFiniteIntegral_iff_eNorm.mp hk.hasFiniteIntegral) ?_)
  exact (two_eq hu.aestronglyMeasurable).trans_lt hu.eLpNorm_lt_top

theorem transport_mem (ht : 0 < τ) (d : Plane) (hu : MemLp u 2 volume) :
    MemLp (transport τ d u) 2 volume :=
  (HeatBalanceProof.heat_mem hu ht).comp_measurePreserving (measurePreserving_sub_right volume d)

theorem deriv_mem (ht : 0 < τ) (d : Plane) (hu : MemLp u 2 volume) (i : Fin 2) :
    MemLp (Dx i (transport τ d u)) 2 volume := by
  obtain ⟨hd,hm⟩ := PlaneGradient.heat_regular hu ht
  have he : Dx i (transport τ d u) = fun y => Dx i (Extension.heat u τ) (y-d) := by
    funext y
    have ha := (hasFDerivAt_comp_sub d).mpr (hd (y-d)).hasFDerivAt
    exact congrArg (fun L : Plane →L[ℝ] Vec => L (axis i)) ha.fderiv
  rw [he]
  exact (hm i).comp_measurePreserving (measurePreserving_sub_right volume d)

theorem heatDiv_mem (ht : 0 < τ) (d : Plane) (hF : MemLp F 2 volume) :
    MemLp (heatDiv τ d F) 2 volume := by
  unfold heatDiv
  simp only [Fin.sum_univ_two]
  exact (deriv_mem ht d (hF.eval 0) 0).add (deriv_mem ht d (hF.eval 1) 1)

theorem deriv_pair (ht : 0 < τ) (d : Plane) (hu : MemLp u 2 volume)
    (hv : SmoothTest univ v) (j : Fin 2) :
    PlaneEnergy.Paired volume v (Dx j (transport τ d u))
      (fun z => ∫ y, -(heatDensity τ (y-z-d) * inner ℝ (u z) (Dx j v y))) := by
  have h := (abs_heat ht d hu).paired (test_mem (Tested.smooth_Dx hv j))
  have he : (fun y => ∫ z, heatDensity τ (y-z-d) • u z) = transport τ d u := by
    funext y
    simp only [transport, Extension.heat, sub_right_comm y d]
  simp only [he, real_inner_smul_left] at h
  have hd : Differentiable ℝ (transport τ d u) := fun y =>
    ((hasFDerivAt_comp_sub d).mpr ((PlaneGradient.heat_regular hu ht).1 (y-d)).hasFDerivAt).differentiableAt
  have hi := Tested.integrable_inner (deriv_mem ht d hu j) (test_mem hv)
  have hp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := transport τ d u) (g := v) (v := axis j)
    hi h.left (Tested.integrable_inner (transport_mem ht d hu) (test_mem hv))
    (fun y _ => hd y) (fun y _ => hv.1.differentiable (by simp) y)
  simp only [integral_neg]
  refine ⟨hi,h.right.neg,?_⟩
  rw [integral_neg]
  exact (neg_eq_iff_eq_neg.mp hp.symm).trans (congrArg Neg.neg h.eq)

theorem curl_heatDiv (ht : 0 < τ) (d : Plane) (hF : MemLp F 2 volume)
    (hg : SmoothTest univ g) :
    (∫ y, curlTerm (heatDiv τ d F y) g y) = source τ d F g := by
  have hv := test_rotated hg
  have h := Paired.sum (fun j => deriv_pair ht d (hF.eval j) hv j)
  simp only [curlTerm_eq, source]
  refine h.eq.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  have hi (j : Fin 2) : Integrable (fun y =>
      -(heatDensity τ (y-z-d) * inner ℝ (F z j) (Dx j (Geometry.streamVelocity g) y))) := by
    have ha := Dirichlet.int_dot
      (show Continuous (fun y => heatDensity τ (y-z-d) • F z j) from
        ((continuous_heatDensity τ).comp
          ((continuous_id.sub continuous_const).sub continuous_const)).smul continuous_const)
      (Tested.smooth_Dx hv j)
    simp only [real_inner_smul_left] at ha
    exact ha.neg
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [forceTerm_eq _ hg.1, pair, grad, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]

theorem applied_project (ht : 0 < τ) (d : Plane) (hF : MemLp F 2 volume) :
    applied τ d F =ᵐ[volume] project (heatDiv_mem ht d hF) :=
  project_eq _ (abs_applied ht d hF).memLp (solenoidal_applied ht d hF)
    fun _ hg => (curl_applied ht d hF hg).trans (curl_heatDiv ht d hF hg).symm

end Finn.PlaneHelmholtz
