-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneForce

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneForce

open FarSource Vorticity
open scoped ContDiff

/-! One index per Hessian coefficient of the stress, first-order
coefficient of the cutoff, or second-order coefficient of the cutoff. -/

abbrev Index := (Fin 2 × Fin 2) ⊕ (Fin 2 ⊕ (Fin 2 × Fin 2))

def coeff (c : Coefficients) : Index → ℝ → Scalar
  | .inl (i,j) => fun r z => A (c.force r z) i j
  | .inr (.inl i) => c.first i
  | .inr (.inr (i,j)) => c.second i j

def probe (g : Scalar) : Index → Scalar
  | .inl (i,j) => Dx j (Dx i g)
  | .inr (.inl i) => -Dx i g
  | .inr (.inr (i,j)) => Dx i (Dx j g)

def integrand (c : Coefficients) (g : Scalar) (r : ℝ) (x z : Plane) : ℝ :=
  ∑ k, coeff c k r z * probe g k (z+x)

def R (c : Coefficients) (g : Scalar) (r : ℝ) (x : Plane) :=
  ∑ k, response (coeff c k) (probe g k) r x

structure Load (s t : ℝ) (p : ℝ≥0∞) (c : Coefficients) : Prop where
  lower : 2 ≤ p
  finite : p ≠ ⊤
  first : ∀ i, MemLp (Function.uncurry (c.first i)) p (strip s t)
  second : ∀ i j, MemLp (Function.uncurry (c.second i j)) p (strip s t)
  stress : MemLp (Function.uncurry c.force) p (strip s t)

variable {s t : ℝ} {p : ℝ≥0∞} {c : Coefficients} {g : Scalar}

theorem Load.component (hl : Load s t p c) (k : Index) :
    MemLp (Function.uncurry (coeff c k)) p (strip s t) := by
  rcases k with ⟨i,j⟩ | (i | ⟨i,j⟩)
  · have hm := hl.stress.eval j
    unfold coeff A U
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte,neg_neg]
      exact hm.eval_piLp 1
    · simp only [hi, ↓reduceIte]
      exact (hm.eval_piLp 0).neg
  · exact hl.first i
  · exact hl.second i j

theorem test_dx (hg : SmoothTest univ g) (i : Fin 2) : SmoothTest univ (Dx i g) :=
  ⟨smooth_Dx hg.1 i, hg.2.1.fderiv_apply ℝ (axis i), subset_univ _⟩

theorem probe_smooth (hg : SmoothTest univ g) (k : Index) : SmoothTest univ (probe g k) := by
  rcases k with ⟨i,j⟩ | (i | ⟨i,j⟩)
  · exact test_dx (test_dx hg i) j
  · have hd := test_dx hg i
    exact ⟨hd.1.neg,hd.2.1.neg,subset_univ _⟩
  · exact test_dx (test_dx hg j) i

theorem Load.bound (hl : Load s t p c) (hg : SmoothTest univ g) (k : Index) :
    Bound s t (coeff c k) (probe g k) :=
  PlaneForce.bound (hl.component k) hl.lower hl.finite (probe_smooth hg k)

theorem integrand_eq (c : Coefficients) (g : Scalar) (r : ℝ) (x z : Plane) :
    integrand c g r x z = forceTerm (c.force r z) (moved g x) z -
      (∑ i, c.first i r z * Dx i (moved g x) z) +
      ∑ i, ∑ j, c.second i j r z * Dx i (Dx j (moved g x)) z := by
  simp only [integrand,Fintype.sum_sum_type,Fintype.sum_prod_type,coeff,probe,
    forceTerm,dx_moved,moved,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  ring

theorem Load.response_joint (hl : Load s t p c) (hg : SmoothTest univ g) :
    HeatPair.Joint s t (R c g) := by
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ => (hl.bound hg k).joint

theorem Load.response_sections (hl : Load s t p c) (hg : SmoothTest univ g) (x : Plane) :
    AEStronglyMeasurable (fun r => R c g r x) (time s t) :=
  Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hl.bound hg k).sections x

theorem Load.response_bound (hl : Load s t p c) (hg : SmoothTest univ g) :
    ∃ K : ℝ → ℝ, IntegrableOn K (Ioo s t) ∧
      ∀ᵐ r ∂time s t, ∀ x, |R c g r x| ≤ K r := by
  choose B hB ha using fun k => (hl.bound hg k).majorant
  refine ⟨fun r => ∑ k, B k r, integrable_finsetSum _ (fun i _ => hB i), ?_⟩
  filter_upwards [ae_all_iff.mpr ha] with r hr x
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact abs_integral_le_integral_abs.trans (hr i x).2

theorem Load.response_integrable (hl : Load s t p c) (hg : SmoothTest univ g) (x : Plane) :
    IntegrableOn (fun r => R c g r x) (Ioo s t) := by
  obtain ⟨_,hK,h⟩ := hl.response_bound hg
  exact hK.mono' (hl.response_sections hg x) (h.mono fun _ hr => hr x)

theorem Load.recover (hl : Load s t p c) (hg : SmoothTest univ g) :
    ∀ᵐ r ∂time s t, ∀ x, Integrable (integrand c g r x) ∧
      (∫ z, integrand c g r x z) = R c g r x := by
  choose _ _ ha using fun k => (hl.bound hg k).majorant
  filter_upwards [ae_all_iff.mpr ha] with r hr x
  exact ⟨integrable_finsetSum _ (fun k _ => (hr k x).1),
    integral_finsetSum _ (fun k _ => (hr k x).1)⟩

end Finn.PlaneForce
