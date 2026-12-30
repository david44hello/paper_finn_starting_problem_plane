-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneTerms
public import Finn.PlaneUniqueTime
public import Finn.PlaneUniqueSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneForce

open Vorticity FarSource PlaneUnique
open scoped ContDiff

/-! Testing the distributional equation with a product of a time
cutoff and a translated spatial function. -/

variable {s t r : ℝ} {h η : Speed} {w : Flow} {c : Coefficients} {g : Scalar}
  {p q : ℝ≥0∞} {I : Set ℝ}

def separated (η : Speed) (g : Scalar) : Probe := fun u => η u.1 * g u.2

theorem scalar_test (hη : TimeTest I η) (hg : SmoothTest univ g) :
    ScalarTest I (separated η g) := by
  refine ⟨(hη.1.comp contDiff_fst).mul (hg.1.comp contDiff_snd),
    time_space_compact hη.2.1 hg.2.1,?_⟩
  have hs : tsupport (separated η g) ⊆ Prod.fst ⁻¹' tsupport η :=
    closure_minimal (fun _ he => subset_tsupport η (left_ne_zero_of_mul he))
      ((isClosed_tsupport _).preimage continuous_fst)
  exact fun _ hx => ⟨hη.2.2 (hs hx),mem_univ _⟩

theorem adj_sep (hη : TimeTest I η) (hg : SmoothTest univ g) (h : Speed) (r : ℝ) :
    adj h (separated η g) r = deriv η r • g + η r • comm g (h r) := by
  have he : slice (dt (separated η g)) r = deriv η r • g := by
    funext z
    change dt (separated η g) (r,z) = deriv η r * g z
    rw [← dt_slice (scalar_test hη hg).1]
    exact deriv_mul_const (hη.1.differentiable (by simp) r) (g z)
  have hs : slice (separated η g) r = η r • g := rfl
  unfold adj Δs
  rw [he,hs,Dx_scale hg.1,Dx_scale hg.1,Dx_scale (smooth_Dx hg.1 0),Dx_scale (smooth_Dx hg.1 1)]
  funext z
  simp [Vorticity.comm,Δs]
  ring

private theorem curl_sep (hη : TimeTest I η) (hg : SmoothTest univ g) (h : Speed)
    (r : ℝ) (v : Vec) (z : Plane) :
    curlTerm v (adj h (separated η g) r) z =
      deriv η r * curlTerm v g z + η r *
        ((curlTerm v (Dx 0 (Dx 0 g)) z + curlTerm v (Dx 1 (Dx 1 g)) z) +
          h r * curlTerm v (Dx 0 g) z) := by
  have ha : ContDiff ℝ ∞ (deriv η r • g) := hg.1.const_smul (deriv η r)
  have hb : ContDiff ℝ ∞ (η r • Vorticity.comm g (h r)) := (smooth_comm hg.1 (h r)).const_smul (η r)
  have hc : ContDiff ℝ ∞ (h r • Dx 0 g) := (smooth_Dx hg.1 0).const_smul (h r)
  have he (i : Fin 2) : Dx i (comm g (h r)) =
      h r • Dx i (Dx 0 g) + (Dx i (Dx 0 (Dx 0 g)) + Dx i (Dx 1 (Dx 1 g))) := by
    rw [Vorticity.comm,Dx_add hc (smooth_lap hg.1),Dx_scale (smooth_Dx hg.1 0),Δs,
      Dx_add (smooth_Dx (smooth_Dx hg.1 _) _) (smooth_Dx (smooth_Dx hg.1 _) _)]
  simp only [adj_sep hη hg,curlTerm,Dx_add ha hb,Dx_scale hg.1,Dx_scale (smooth_comm hg.1 _),
    he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_two]
  ring

theorem balance_sep (hη : TimeTest I η) (hg : SmoothTest univ g) (h : Speed)
    (w : Flow) (c : Coefficients) (x : Plane) (r : ℝ) (z : Plane) :
    CurlFlow.balance h w c (separated η (moved g x)) (r,z) =
      deriv η r * curlTerm (w r z) (moved g x) z + η r *
        ((curlTerm (w r z) (moved (Dx 0 (Dx 0 g)) x) z +
          curlTerm (w r z) (moved (Dx 1 (Dx 1 g)) x) z) +
          h r * curlTerm (w r z) (moved (Dx 0 g) x) z + integrand c g r x z) := by
  have hx := smooth_moved hg x
  have hb : slice (separated η (moved g x)) r = η r • moved g x := rfl
  simp only [CurlFlow.balance,curl_sep hη hx,integrand_eq,hb,forceTerm,
    Dx_scale hx.1,Dx_scale (smooth_Dx hx.1 _),Pi.smul_apply,smul_eq_mul,Fin.sum_univ_two]
  simp only [dx_moved]
  ring

def source (w : Flow) (c : Coefficients) (h : Speed) (g : Scalar) (x : Plane) (r : ℝ) :=
  Δs (M w g r) x + h r * Dx 0 (M w g r) x + R c g r x

theorem balance_integral (hη : TimeTest I η) (hg : SmoothTest univ g)
    (h : Speed) (hp : 1 ≤ p) (hw : MemLp (w r) p volume) (x : Plane)
    (hR : Integrable (integrand c g r x) ∧ (∫ z, integrand c g r x z) = R c g r x) :
    (∫ z, CurlFlow.balance h w c (separated η (moved g x)) (r,z)) =
      deriv η r * M w g r x + η r * source w c h g x r := by
  have hi (a : Scalar) (ha : SmoothTest univ a) := CurlFlow.curl_integrable hw hp (smooth_moved ha x)
  have h₀ := hi _ hg
  have h₁ := hi _ (test_dx hg 0)
  have h₂ := hi _ (test_dx (test_dx hg 0) 0)
  have h₃ := hi _ (test_dx (test_dx hg 1) 1)
  have h₄ := (h₂.add h₃).add (h₁.const_mul (h r))
  simp_rw [balance_sep hη hg]
  erw [integral_add (h₀.const_mul (deriv η r)) ((h₄.add hR.1).const_mul (η r)),
    integral_const_mul, integral_const_mul, integral_add h₄ hR.1,hR.2,
    integral_add (h₂.add h₃) (h₁.const_mul _),integral_add h₂ h₃,integral_const_mul]
  simp only [source,Δs,Pi.add_apply,M_Dx hp hw hg,M_Dx hp hw (test_dx hg _)]
  rfl

end Finn.PlaneForce
