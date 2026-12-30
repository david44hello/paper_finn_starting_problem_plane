-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Kernels
public import Finn.KernelProjection
public import Finn.SpaceTimeWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Reference

/-! Comparison of the paper's formulas. These definitions are written
out independently of the implementation. Lean checks that each full
statement agrees by definitional equality with its proved counterpart. -/

abbrev Plane := ℝ × ℝ

def radius (y : Plane) : ℝ := Real.sqrt (y.1 ^ 2 + y.2 ^ 2)

def wake (y : Plane) : ℝ := Real.sqrt |y.1| + |y.2|

def kappa (y : Plane) : ℝ :=
  if 1/2 ≤ radius y then (wake y ^ 2)⁻¹ else (radius y)⁻¹

def bracket (y : Plane) (τ : ℝ) : ℝ := radius (y - (τ, 0)) + Real.sqrt τ

/-- Lemma 4. The three parts of the paper give four bounds here.
The time estimates use j = 0, 1 and |w| ≥ 1/2, with an extra j = 1
bound for 0 < |w| ≤ 1. For each j = 0, 1 the separated shifts have
|y| ≥ 2, |z| ≤ 2 and |y-z| ≥ 1/2. The convolution uses |y|, |z| ≥ 2. -/
theorem lemma4 :
    (∀ j : ℕ, j ≤ 1 → ∀ w : Plane, 1/2 ≤ radius w →
      (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((bracket w τ ^ (2+j))⁻¹)) ≤
        ENNReal.ofReal (128 * (wake w ^ (1+j))⁻¹)) ∧
    (∀ w : Plane, 0 < radius w → radius w ≤ 1 →
      (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((bracket w τ ^ 3)⁻¹)) ≤
        ENNReal.ofReal (3 * (radius w)⁻¹)) ∧
    (∀ j : ℕ, j ≤ 1 → ∀ y : Plane, 2 ≤ radius y →
      (∫⁻ τ in Ioi (0 : ℝ), ⨆ z ∈ {z : Plane | radius z ≤ 2 ∧ 1/2 ≤ radius (y-z)},
        ENNReal.ofReal ((bracket (y-z) τ ^ (2+j))⁻¹)) ≤
        ENNReal.ofReal (5488 * (wake y ^ (1+j))⁻¹)) ∧
    (∀ y : Plane, 2 ≤ radius y →
      (∫⁻ z : Plane in {z | 2 ≤ radius z},
        ENNReal.ofReal (kappa (y-z) * (wake z ^ 2)⁻¹)) ≤
        ENNReal.ofReal (1536 / wake y)) := by
  exact Finn.lemma4

abbrev Vec := EuclideanSpace ℝ (Fin 2)
abbrev Tensor := Fin 2 → Vec
abbrev Force := Plane → Tensor
abbrev Stress := ℝ → Force

def Start (h : ℝ → ℝ) : Prop :=
  Continuous h ∧ Monotone h ∧ (∀ t ≤ 0, h t = 0) ∧ (∀ t ≥ 1, h t = 1)

namespace ShiftDrift

def primitive (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, h x
def extendOne (h : ℝ → ℝ) (x : ℝ) : ℝ := if x < 0 then 1 else h x

end ShiftDrift

namespace KernelSpace

/-- The causal vector potential with the speed extended by one at negative times. -/
def potential (h : ℝ → ℝ) (L : ℝ → Plane → Tensor →L[ℝ] Vec)
    (f : ℝ → Plane → Tensor) (t : ℝ) (y : Plane) : Vec :=
  ∫ s in Iio t, ∫ z : Plane,
    L (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
      ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0)) (f s z)

/-- Both stages of the Bochner integral defining the potential exist almost everywhere. -/
def ExistsPotential (h : ℝ → ℝ) (L : ℝ → Plane → Tensor →L[ℝ] Vec)
    (f : ℝ → Plane → Tensor) : Prop :=
  ∀ᵐ t : ℝ, ∀ᵐ y : Plane,
    let g := fun (s : ℝ) (z : Plane) =>
      L (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
        ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0)) (f s z)
    (∀ᵐ s ∂volume.restrict (Iio t), Integrable (g s)) ∧
      IntegrableOn (fun s => ∫ z, g s z) (Iio t)

end KernelSpace

open Finn.Reference.KernelSpace

abbrev HeatKernel := ℝ → Plane → Tensor →L[ℝ] Vec

/-- The order-one derivative bound on the projected heat kernel, with the
norm of a matrix taken here as the maximum of the lengths of its columns. -/
def ProjectedKernelBound (L : HeatKernel) (C : ℝ) : Prop :=
  Measurable (Function.uncurry L) ∧
  ∀ τ > 0, ∀ z, ‖L τ z‖ ≤ C * ((radius z + Real.sqrt τ) ^ 3)⁻¹

/-- Lemma 8 for a jointly measurable operator kernel satisfying
‖L(τ,z)‖ ≤ C/(|z| + √τ)³ for τ > 0 and fixed C ≥ 0. The operator norm uses
maximum Euclidean column length for stresses. The estimate is uniform over L²
space-time stresses and continuous nondecreasing speeds equal to zero
for t ≤ 0 and one for t ≥ 1. -/
theorem lemma8_eLpNorm (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ h, Start h → ∀ L, ProjectedKernelBound L C →
    ∀ f : Stress, MemLp (Function.uncurry f) 2 volume →
      ExistsPotential h L f ∧
      MemLp (Function.uncurry fun t y => (wake y)⁻¹ • potential h L f t y) 2 volume ∧
      eLpNorm (Function.uncurry fun t y => (wake y)⁻¹ • potential h L f t y) 2 volume ≤
        ENNReal.ofReal A * eLpNorm (Function.uncurry f) 2 volume := by
  exact Finn.lemma8_eLpNorm C hC

abbrev Field := Plane → Vec
def axis (i : Fin 2) : Plane := if i = 0 then (1, 0) else (0, 1)
def Dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (u : Plane → E) (y : Plane) : E := fderiv ℝ u y (axis i)
def divV (u : Field) (y : Plane) : ℝ := ∑ i, Dx i u y i

namespace Vorticity
def U (u : Vec) (i : Fin 2) : ℝ := if i = 0 then -u 1 else u 0
def A (B : Tensor) (i j : Fin 2) : ℝ := -U (B j) i
end Vorticity

namespace Adjoint
def heatDensity (τ : ℝ) (x : Plane) : ℝ :=
  Real.exp (-(radius x ^ 2) / (4*τ)) / (4 * Real.pi * τ)
end Adjoint

namespace Representation.Oseen
def turn (x : Plane) : Vec := !₂[-x.2, x.1]
def moment (k : ℕ) (τ r : ℝ) :=
  ∫ s in Ioc (0:ℝ) (1/(4*τ)), s^k * Real.exp (-(r^2*s))
def regularized (τ : ℝ) (x : Plane) : Vec :=
  (2 * Real.pi)⁻¹ • (moment 0 τ (radius x) • turn x)
end Representation.Oseen

/-- Lemma 8. The inverse-curl identities and the matrix kernel formula
hold at positive lag. The weighted estimate holds for L² space-time
stresses and continuous nondecreasing speeds equal to zero for t ≤ 0
and one for t ≥ 1. -/
theorem lemma8_explicit :
    (∀ τ > (0:ℝ), ∀ x : Plane, divV (Representation.Oseen.regularized τ) x = 0 ∧
      Dx 0 (Representation.Oseen.regularized τ) x 1 -
        Dx 1 (Representation.Oseen.regularized τ) x 0 = Adjoint.heatDensity τ x) ∧
    ∃ L : HeatKernel, ProjectedKernelBound L 2816 ∧
      (∀ τ > (0:ℝ), ∀ x F, L τ x F = ∑ i, ∑ j, Vorticity.A F i j •
        Dx j (Dx i (Representation.Oseen.regularized τ)) x) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ h, Start h → ∀ f : Stress,
        MemLp (Function.uncurry f) 2 volume →
        ExistsPotential h L f ∧
        MemLp (Function.uncurry fun t y => (wake y)⁻¹ • potential h L f t y) 2 volume ∧
        eLpNorm (Function.uncurry fun t y => (wake y)⁻¹ • potential h L f t y) 2 volume ≤
          ENNReal.ofReal A * eLpNorm (Function.uncurry f) 2 volume := by
  exact Finn.lemma8_explicit

open scoped ContDiff

def SmoothTest (Ω : Set Plane) (φ : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def Solenoidal (Ω : Set Plane) (u : Field) : Prop :=
  ∀ φ : Plane → ℝ, SmoothTest univ φ →
    (∫ y, ∑ i, u y i * Dx i φ y ∂volume.restrict Ω) = 0

namespace PlaneHelmholtz

def transport (τ : ℝ) (d : Plane) (u : Field) : Field :=
  fun y => ∫ z, Adjoint.heatDensity τ (y-d-z) • u z

def heatDiv (τ : ℝ) (d : Plane) (F : Force) : Field :=
  fun y => ∑ j, Dx j (transport τ d (fun z => F z j)) y

end PlaneHelmholtz

/-- For every positive lag, displacement and spatial L² stress, the spatial
integral is the orthogonal projection of the divergence of the transported
heat flow onto solenoidal L² fields. The estimate holds for L² space-time
stresses and continuous nondecreasing speeds zero through time zero and
one from time one, extended by one at negative times in the potential. -/
theorem lemma8_projected :
    ∃ L : HeatKernel, ProjectedKernelBound L 2816 ∧
    (∀ τ : ℝ, 0 < τ → ∀ d : Plane, ∀ F : Force, MemLp F 2 volume →
      let u : Field := fun y => ∫ z, L τ (y-z-d) (F z)
      let w := PlaneHelmholtz.heatDiv τ d F
      (∀ᵐ y : Plane, Integrable (fun z => L τ (y-z-d) (F z))) ∧
      MemLp w 2 volume ∧ MemLp u 2 volume ∧ Solenoidal univ u ∧
      ∀ v : Field, MemLp v 2 volume → Solenoidal univ v →
        Integrable (fun y => inner ℝ (w y - u y) (v y)) ∧
        (∫ y, inner ℝ (w y - u y) (v y)) = 0) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ h, Start h → ∀ f : Stress, MemLp (Function.uncurry f) 2 volume →
      ExistsPotential h L f ∧
      MemLp (Function.uncurry fun t y => (wake y)⁻¹ •
        potential h L f t y) 2 volume ∧
      eLpNorm (Function.uncurry fun t y => (wake y)⁻¹ •
        potential h L f t y) 2 volume ≤
          ENNReal.ofReal A * eLpNorm (Function.uncurry f) 2 volume := by
  exact Finn.lemma8_projected

abbrev Flow := ℝ → Field

def Body (K : Set Plane) : Prop :=
  K.Nonempty ∧ K ⊆ {y | radius y < 1} ∧ IsCompact K ∧ IsConnected K ∧ IsConnected Kᶜ ∧
  ∀ x ∈ frontier K, ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
    ∃ ρ : Plane → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      ∀ y ∈ U, y ∈ K ↔ ρ y ≤ 0

def grad (f : Field) (y : Plane) : Tensor := fun j => Dx j f y
def lap (f : Field) (y : Plane) : Vec := ∑ j, Dx j (Dx j f) y
def matrixSize (A : Tensor) : ℝ := Real.sqrt (∑ j, ‖A j‖ ^ 2)

def ZeroTrace (Ω : Set Plane) (z : Field) (G : Force) : Prop :=
  let μ := volume.restrict Ω
  MemLp z 2 μ ∧ MemLp G 2 μ ∧
  ∃ v : ℕ → Field, (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (v n - z) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (grad (v n) - G) 2 μ) atTop (𝓝 0)

def InitialMomentum (Ω : Set Plane) (T : ℝ) (h : ℝ → ℝ) (z₀ : Field)
    (z : Flow) (f : Stress) : Prop :=
  ∀ φ : Flow, (ContDiff ℝ ∞ (Function.uncurry φ) ∧ HasCompactSupport (Function.uncurry φ) ∧
      tsupport (Function.uncurry φ) ⊆ Iio T ×ˢ Ω ∧ ∀ t y, divV (φ t) y = 0) →
    let μ := (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)
    let integrand := fun p : ℝ × Plane =>
      inner ℝ (z p.1 p.2) (deriv (fun r => φ r p.2) p.1 +
        h p.1 • Dx 0 (φ p.1) p.2 + lap (φ p.1) p.2) -
        ∑ j, inner ℝ (f p.1 p.2 j) (Dx j (φ p.1) p.2)
    Integrable integrand μ ∧
      (∫ p, integrand p ∂μ) = -(∫ y in Ω, inner ℝ (z₀ y) (φ 0 y))

def EnergySolution (Ω : Set Plane) (T : ℝ) (h : ℝ → ℝ) (z₀ : Field)
    (f : Stress) (z : Flow) : Prop :=
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo 0 T)
  MemLp z₀ 2 μ ∧ Solenoidal Ω z₀ ∧ MemLp (Function.uncurry f) 2 (ν.prod μ) ∧
  MemLp (Function.uncurry z) 2 (ν.prod μ) ∧
  (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ᵐ s ∂ν, eLpNorm (z s) 2 μ ≤ M) ∧
  (∃ G : Stress, MemLp (Function.uncurry G) 2 (ν.prod μ) ∧
    ∀ᵐ s ∂ν, ZeroTrace Ω (z s) (G s) ∧ ∀ᵐ y ∂μ, (∑ i, G s y i i) = 0) ∧
  InitialMomentum Ω T h z₀ z f

/-- Lemma 9. K is nonempty, compact, connected, contained in the open unit
disk with connected complement and smooth regularly defined boundary.
Take 0 < a ≤ 1/4, T > 0, and a continuous nondecreasing speed zero through
time zero and one from time one. The initial field is solenoidal in L²
with zero normal component. The stress, velocity and weak gradient are
in space-time L². The velocity has essentially bounded L² norm and almost
everywhere in time has zero boundary trace and zero divergence. It satisfies
the weak momentum equation with its initial term for smooth solenoidal
tests compactly supported in (−∞,T) × Ω, where Ω = (aK)ᶜ. The constant
is uniform in a, h and T. -/
theorem lemma9 {K : Set Plane} (hK : Body K) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Start h → ∀ T > 0,
    let Ω := ((fun x : Plane => a • x) '' K)ᶜ
    ∀ z₀ f z, EnergySolution Ω T h z₀ f z →
    (∫⁻ t in Ioo 0 T, eLpNorm (z t) 2 (volume.restrict (Ω ∩ {y | radius y < 2})) ^ 2) +
    (∫⁻ t in Ioo 0 T, ∫⁻ y in {y | 2 ≤ radius y},
      ENNReal.ofReal (((wake y)^2)⁻¹ * ‖z t y‖^2)) ≤
    ENNReal.ofReal C * (eLpNorm z₀ 2 (volume.restrict Ω) ^ 2 +
      ∫⁻ t in Ioo 0 T, ∫⁻ y in Ω, ENNReal.ofReal (matrixSize (f t y) ^ 2)) := by
  obtain ⟨C,hC,h⟩ := Finn.lemma9_weak hK
  refine ⟨C,hC,?_⟩
  intro a ha h' hh T hT Ω z₀ f z hz
  obtain ⟨hd,hs,hf,hm,hb,hg,he⟩ := hz
  refine h a ha h' hh T hT z₀ f z ⟨⟨hd,hs⟩,hf,hm,hb,hg,?_⟩
  intro φ hφ
  unfold EnergyTest.density
  simp only [Pi.zero_apply,inner_zero_left,add_zero]
  exact he φ hφ

end Finn.Reference
