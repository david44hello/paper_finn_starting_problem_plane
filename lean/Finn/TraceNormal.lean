-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Poincare
public import Finn.DualMildSpace

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Finn.TraceNormal

/-! Lemma 9. The zero extension of the weak gradient differentiates
the zero extension of the velocity, even for tests crossing the boundary. -/

private theorem parts_component {Ω : Set Plane} (hm : MeasurableSet Ω)
    {u : Field} {G : Force} (hz : ZeroTrace Ω u G)
    {φ : Plane → ℝ} (hφ : SmoothTest univ φ) (i : Fin 2) :
    (∫ y, u y i * Dx i φ y ∂dx Ω) = -(∫ y, G y i i * φ y ∂dx Ω) := by
  let e : Vec := EuclideanSpace.single i 1
  have hv : SmoothTest univ (fun y => φ y • e) :=
    ⟨hφ.1.smul contDiff_const, hφ.2.1.smul_right, subset_univ _⟩
  have hd (y : Plane) : Dx i (fun z => φ z • e) y = Dx i φ y • e := by
    rw [Dx, fderiv_smul_const (hφ.1.differentiable (by simp) y)]
    rfl
  have he (v : Vec) (c : ℝ) : inner ℝ v (c • e) = v i * c := by
    simp [real_inner_smul_right, e, EuclideanSpace.inner_single_right, mul_comm]
  have hcol : (fun y => Ω.indicator G y i) = Ω.indicator (fun y => G y i) := by
    funext y
    by_cases hy : y ∈ Ω <;> simp [hy]
  have hpair (f g : Field) : pairing univ (Ω.indicator f) g = pairing Ω f g := by
    simpa only [pairing, dx, Measure.restrict_univ, Weak.dot] using
      Tested.dot_indicator_left hm f g
  have h := DualMild.parts (Poincare.zeroTrace_indicator hm hz) hv i
  rw [hcol, hpair, hpair] at h
  simpa only [pairing, hd, he] using neg_eq_iff_eq_neg.mp h.symm

/-- A zero-trace velocity with trace-free weak gradient has zero normal
trace in the whole-plane scalar test formulation. -/
theorem solenoidal {Ω : Set Plane} (ho : IsOpen Ω) {u : Field} {G : Force}
    (hz : ZeroTrace Ω u G) (hdiv : ∀ᵐ y ∂dx Ω, (∑ i, G y i i) = 0) :
    Solenoidal Ω u := by
  intro φ hφ
  have mem {ψ : Plane → ℝ} (hψ : SmoothTest univ ψ) : MemLp ψ 2 (dx Ω) :=
    (hψ.1.continuous.memLp_of_hasCompactSupport (μ := volume) hψ.2.1).restrict Ω
  have hu (i : Fin 2) : Integrable (fun y => u y i * Dx i φ y) (dx Ω) :=
    (hz.1.eval_piLp i).integrable_mul (mem (Dirichlet.test_Dx hφ i))
  have hG (i : Fin 2) : Integrable (fun y => G y i i * φ y) (dx Ω) :=
    ((hz.2.1.eval i).eval_piLp i).integrable_mul (mem hφ)
  rw [integral_finsetSum _ (fun i _ => hu i)]
  simp_rw [parts_component ho.measurableSet hz hφ]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hG i), neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [hdiv] with y hy
  rw [← Finset.sum_mul, hy, zero_mul, Pi.zero_apply]

end Finn.TraceNormal
