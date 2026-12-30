-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteDecode

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteTests


open scoped ContDiff
open Finn.Finite EnergyTest
variable {Ω : Set Plane} {k : ℝ} {h : Speed} {φ ψ u b c e : Flow} {F G : Stress}

private theorem dx_add (hφ : Test Ω (Iio k) φ) (hψ : Test Ω (Iio k) ψ)
    (t : ℝ) (x : Plane) (i : Fin 2) :
    Dx i ((φ+ψ) t) x = Dx i (φ t) x + Dx i (ψ t) x := by
  have h₀ := (MildWeak.smooth_of_test hφ).probe.smooth t
  have h₁ := (MildWeak.smooth_of_test hψ).probe.smooth t
  rw [Pi.add_apply,Dx,fderiv_add (h₀.differentiable (by simp) x)
    (h₁.differentiable (by simp) x)]
  rfl

private theorem dx_mul (hφ : Test Ω (Iio k) φ) (r t : ℝ) (x : Plane) (i : Fin 2) :
    Dx i ((r • φ) t) x = r • Dx i (φ t) x := by
  rw [Pi.smul_apply,Dx,fderiv_const_smul
    (((MildWeak.smooth_of_test hφ).probe.smooth t).differentiable (by simp) x)]
  rfl

def tests (Ω : Set Plane) (k : ℝ) : Submodule ℝ Flow where
  carrier := {φ | Test Ω (Iio k) φ}
  zero_mem' := by
    change Test Ω (Iio k) 0
    refine ⟨contDiff_const,HasCompactSupport.zero,?_,?_⟩
    · change tsupport (0 : ℝ × Plane → Vec) ⊆ _
      simp
    · simp [divV,Dx]
  add_mem' := by
    intro φ ψ hφ hψ
    change Test Ω (Iio k) φ at hφ
    change Test Ω (Iio k) ψ at hψ
    refine ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
      (tsupport_add _ _).trans (union_subset hφ.2.2.1 hψ.2.2.1),?_⟩
    intro t x
    simp only [divV,dx_add hφ hψ,PiLp.add_apply,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (hφ.2.2.2 t x) (hψ.2.2.2 t x)).trans (add_zero _)
  smul_mem' := by
    intro r φ hφ
    change Test Ω (Iio k) φ at hφ
    refine ⟨hφ.1.const_smul r,hφ.2.1.smul_left (f := fun _ => r),
      (tsupport_smul_subset_right (fun _ => r) _).trans hφ.2.2.1,?_⟩
    intro t x
    simp only [divV,dx_mul hφ r,PiLp.smul_apply,← Finset.smul_sum]
    exact congrArg (r • ·) (hφ.2.2.2 t x) |>.trans (smul_zero r)

def liftLinear (Ω : Set Plane) (k : ℝ)
    (f : Flow → ℝ × Plane → Triple)
    (hm : ∀ φ, Test Ω (Iio k) φ → MemLp (f φ) 2 (cylinder Ω k))
    (ha : ∀ φ ψ, Test Ω (Iio k) φ → Test Ω (Iio k) ψ → f (φ+ψ) = f φ + f ψ)
    (hs : ∀ r : ℝ, ∀ φ, Test Ω (Iio k) φ → f (r • φ) = r • f φ) :
    tests Ω k →ₗ[ℝ] Y Ω k where
  toFun φ := pack Ω k (f φ.val)
  map_add' := by
    intro φ ψ
    change pack Ω k (f (φ.val+ψ.val)) = _
    rw [ha _ _ φ.property ψ.property]
    have hφ := hm _ φ.property
    have hψ := hm _ ψ.property
    simp only [pack,dite_eq_left (hφ.add hψ),dite_eq_left hφ,dite_eq_left hψ]
    rfl
  map_smul' := by
    intro r φ
    change pack Ω k (f (r • φ.val)) = r • pack Ω k (f φ.val)
    rw [hs _ _ φ.property]
    have hφ := hm _ φ.property
    simp only [pack,dite_eq_left (hφ.const_smul r),dite_eq_left hφ]
    rfl

def J (Ω : Set Plane) (k : ℝ) : tests Ω k →ₗ[ℝ] Y Ω k :=
  liftLinear Ω k jet (fun _ => FiniteDecode.jet_mem) (by
    intro φ ψ hφ hψ
    funext p
    change jet (φ+ψ) p = jet φ p + jet ψ p
    simp only [jet,dx_add hφ hψ]
    ext1 i
    fin_cases i <;> rfl) (by
    intro r φ hφ
    funext p
    change jet (r • φ) p = r • jet φ p
    simp only [jet,dx_mul hφ r]
    ext1 i
    fin_cases i <;> rfl)

private theorem dt (hφ : Test Ω (Iio k) φ) (y : Plane) :
    Differentiable ℝ (fun t => φ t y) :=
  (hφ.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)

def A (Ω : Set Plane) (k : ℝ) (h : Speed) (hh : MeasurableSpeed h) :
    tests Ω k →ₗ[ℝ] Y Ω k :=
  liftLinear Ω k (adj h) (fun _ => FiniteDecode.adj_mem hh) (by
    intro φ ψ hφ hψ
    funext p
    have he : deriv (fun t => (φ+ψ) t p.2) p.1 =
        deriv (fun t => φ t p.2) p.1 + deriv (fun t => ψ t p.2) p.1 :=
      ((dt hφ p.2 p.1).hasDerivAt.add (dt hψ p.2 p.1).hasDerivAt).deriv
    change adj h (φ+ψ) p = adj h φ p + adj h ψ p
    simp only [adj,he,dx_add hφ hψ,smul_add,neg_add]
    ext1 i
    fin_cases i <;> simp [triple]
    abel) (by
    intro r φ hφ
    funext p
    have he : deriv (fun t => (r • φ) t p.2) p.1 =
        r • deriv (fun t => φ t p.2) p.1 :=
      ((dt hφ p.2 p.1).hasDerivAt.const_smul r).deriv
    change adj h (r • φ) p = r • adj h φ p
    simp only [adj,he,dx_mul hφ r,smul_comm (h p.1) r]
    ext1 i
    fin_cases i <;> simp [triple,smul_add])

end Finn.FiniteTests
