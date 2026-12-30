-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StreamPrimitive
public import Finn.StreamHorizontal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StreamBuild

open Vorticity StreamPrimitive
open scoped ContDiff
variable {u : Field} {ρ : ℝ → ℝ} {f g : Scalar}

private theorem product (hf : LocallyIntegrable f volume) (hg : SmoothTest univ g) :
    Integrable (fun x => f x * g x) :=
  hf.integrable_smul_right_of_hasCompactSupport hg.1.continuous hg.2.1

private theorem dx (hg : SmoothTest univ g) (i : Fin 2) : SmoothTest univ (Dx i g) :=
  ⟨smooth_Dx hg.1 i,hg.2.1.fderiv_apply ℝ (axis i),subset_univ _⟩

theorem transpose_mean (hρ : Weight ρ) (hf : LocallyIntegrable f volume)
    (hg : SmoothTest univ g) :
    (∫ p, f p * centered ρ g p) =
      (∫ p, f p * g p) - ∫ p : Plane, average ρ f p.2 * g p := by
  let z := fun p : Plane => ρ p.1 * mean g p.2
  have hz : SmoothTest univ z := by
    have he : z = g - centered ρ g := by ext; simp [z,centered]
    have hc := centered_test hρ hg
    rw [he]
    exact ⟨hg.1.sub hc.1,hg.2.1.sub hc.2.1,subset_univ _⟩
  have hi := product hf hz
  have hj := product (snd_local (average_local hρ hf)) hg
  simp only [centered,mul_sub]
  rw [integral_sub (product hf hg) hi]
  congr 1
  refine (integral_prod_symm _ hi).trans (Eq.trans (integral_congr_ae ?_)
    (integral_prod_symm _ hj).symm)
  filter_upwards with y
  simp only [z,← mul_assoc,integral_mul_const,integral_const_mul,average,mean]
  simp_rw [fun x => mul_comm (f (x,y)) (ρ x)]

theorem centered_vertical (hρ : Weight ρ) (hg : SmoothTest univ g) :
    Dx 1 (centered ρ g) = centered ρ (Dx 1 g) := by
  funext p
  have hd := ((hg.1.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hc := ((centered_test hρ hg).1.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  exact hc.unique (hd.sub ((mean_Dx hg p.2).const_mul (ρ p.1)))

theorem vertical_weak (hρ : Weight ρ) (hu : LocallyIntegrable u volume)
    (hs : Solenoidal univ u) (hg : SmoothTest univ g) :
    (∫ p, stream ρ u p * Dx 1 g p) = ∫ p, U (u p) 1 * g p := by
  obtain ⟨G,hG,hx⟩ := testPrimitive ρ hρ g hg
  have h₀ := component_local hu 0
  have h₁ := component_local hu 1
  have he := hs G hG
  rw [Finn.dx,Measure.restrict_univ] at he
  simp only [Fin.sum_univ_two] at he
  rw [integral_add (product h₀ (dx hG 0)) (product h₁ (dx hG 1)), hx] at he
  have hdy : Dx 0 (Dx 1 G) = centered ρ (Dx 1 g) := by
    rw [Dx_comm hG.1, hx, centered_vertical hρ hg]
  have hd := primitive_parts hu (Dx 1 G) (dx hG 1)
  rw [hdy,transpose_mean hρ (primitive_local hu) (dx hg 1)] at hd
  simp only [neg_mul,integral_neg] at hd
  rw [transpose_mean hρ h₀ hg] at he
  have ha := product (primitive_local hu) (dx hg 1)
  have hb := product (snd_local (average_local hρ (primitive_local hu))) (dx hg 1)
  have hc := product (snd_local (vertical_local hρ hu)) (dx hg 1)
  simp only [stream,sub_mul,U,one_ne_zero,↓reduceIte]
  have hab : Integrable (fun x => primitive u x * Dx 1 g x -
      average ρ (primitive u) x.2 * Dx 1 g x) := ha.sub hb
  rw [integral_sub hab hc,integral_sub ha hb,vertical_parts hρ hu hg]
  simp only [neg_mul,integral_neg]
  linarith

theorem stream_weak (hρ : Weight ρ) (hu : LocallyIntegrable u volume)
    (hs : Solenoidal univ u) : Weak u (stream ρ u) := by
  intro i g hg
  fin_cases i
  · exact stream_horizontal hρ hu hg
  · exact vertical_weak hρ hu hs hg

end Finn.StreamBuild
