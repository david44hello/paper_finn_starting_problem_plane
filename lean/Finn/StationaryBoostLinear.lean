-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StationaryBoostHolder

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryBoost

/-! The only analytic input is at order zero. For a continuous stress
one needs the local half-Hölder bound on the continuous velocity. For
half-Hölder stress one needs one continuous derivative. Differentiation
of the weak identities recovers the higher orders. -/

def DivFree (Ω : Set Plane) (U : Field) : Prop :=
  ∀ g : Plane → ℝ, SmoothTest Ω g → (∑ j, ∫ x, U x j * Dx j g x) = 0

/-- Distributional Stokes system with independent stress F. Tests are
supported inside Ω, so all pairings are over the plane. -/
structure Stokes (Ω : Set Plane) (U : Field) (F : Force) : Prop where
  velocity : ContinuousOn U Ω
  stress : ∀ j, ContinuousOn (fun x => F x j) Ω
  free : DivFree Ω U
  momentum : ∀ φ : Field, SmoothTest Ω φ → (∀ x, divV φ x = 0) →
    (∑ j, ((∫ x, inner ℝ (U x) (Dx j (Dx j φ) x)) +
      (∫ x, inner ℝ (F x j) (Dx j φ x)))) = 0

/-- Local linear regularity for divergence-form forcing, at order zero.
The two conclusions are the interior W¹,⁴ and Morrey consequence, and
the interior Schauder consequence, respectively. -/
def LinearRegularity : Prop :=
  ∀ (Ω : Set Plane), IsOpen Ω → ∀ (U : Field) (F : Force), Stokes Ω U F →
    LocalHalf Ω U ∧ ((∀ j, LocalHalf Ω (fun x => F x j)) → ContDiffOn ℝ 1 U Ω)

variable {Ω : Set Plane} {U φ : Field} {F : Force} {k : ℕ}

theorem testDx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Plane → E}
    (hg : SmoothTest Ω g) (i : Fin 2) : SmoothTest Ω (Dx i g) :=
  ⟨Vorticity.smooth_Dx hg.1 i, hg.2.1.fderiv_apply ℝ (axis i),
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans hg.2.2⟩

theorem int_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Vec →L[ℝ] E →L[ℝ] ℝ) {g : Plane → E} (hu : ContinuousOn U Ω)
    (hg : SmoothTest Ω g) : Integrable (fun x => B (U x) (g x)) := by
  have hs : Function.support (fun x => B (U x) (g x)) ⊆ tsupport g := by
    intro x hx
    exact subset_tsupport g (show g x ≠ 0 from fun h => hx (by simp [h]))
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact ((B.continuous.comp_continuousOn (hu.mono hg.2.2)).clm_apply
    hg.1.continuous.continuousOn).integrableOn_compact hg.2.1

private theorem parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Vec →L[ℝ] E →L[ℝ] ℝ) {g : Plane → E} (ho : IsOpen Ω)
    (hu : ContDiffOn ℝ (k+1 : ℕ) U Ω) (hg : SmoothTest Ω g) (i : Fin 2) :
    (∫ x, B (Dx i U x) (g x)) = -(∫ x, B (U x) (Dx i g x)) := by
  symm
  apply neg_eq_iff_eq_neg.mpr
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := B) (f := U) (g := g) (v := axis i)
    (int_bilinear B (diff ho hu i).continuousOn hg)
    (int_bilinear B hu.continuousOn (testDx hg i)) (int_bilinear B hu.continuousOn hg)
    (fun _ hx => differentiable ho hu (hg.2.2 hx))
    (fun x _ => hg.1.differentiable (by simp) x)

theorem int_dot (hu : ContinuousOn U Ω) (hφ : SmoothTest Ω φ) :
    Integrable (fun x => inner ℝ (U x) (φ x)) :=
  int_bilinear (innerSL ℝ) hu hφ

private theorem parts_dot (ho : IsOpen Ω) (hu : ContDiffOn ℝ (k+1 : ℕ) U Ω)
    (hφ : SmoothTest Ω φ) (i : Fin 2) :
    (∫ x, inner ℝ (Dx i U x) (φ x)) = -(∫ x, inner ℝ (U x) (Dx i φ x)) :=
  parts (innerSL ℝ) ho hu hφ i

def coordinate (j : Fin 2) : Vec →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).comp (EuclideanSpace.proj (𝕜 := ℝ) j)

theorem int_coordinate {g : Plane → ℝ} (hu : ContinuousOn U Ω) (hg : SmoothTest Ω g)
    (j : Fin 2) : Integrable (fun x => U x j * g x) :=
  int_bilinear (coordinate j) hu hg

private theorem parts_coordinate {g : Plane → ℝ} (ho : IsOpen Ω)
    (hu : ContDiffOn ℝ (k+1 : ℕ) U Ω) (hg : SmoothTest Ω g) (i j : Fin 2) :
    (∫ x, Dx i U x j * g x) = -(∫ x, U x j * Dx i g x) :=
  parts (coordinate j) ho hu hg i

private theorem commute (hφ : ContDiff ℝ ∞ φ) (i j : Fin 2) :
    Dx i (Dx j φ) = Dx j (Dx i φ) := by
  funext x
  have hd := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  unfold Dx
  simp [fderiv_clm_apply (hd x) (differentiableAt_const _),
    (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (axis i) (axis j)]

private theorem div_test (hφ : SmoothTest Ω φ) (hd : ∀ x, divV φ x = 0)
    (i : Fin 2) (x : Plane) : divV (Dx i φ) x = 0 := by
  have hz : (fun y => Dx 0 φ y 0) + (fun y => Dx 1 φ y 1) = (0 : Plane → ℝ) := by
    funext y
    simpa only [Pi.add_apply, divV, Fin.sum_univ_two, Pi.zero_apply] using hd y
  have h (j : Fin 2) := contDiff_euclidean.mp (testDx hφ j).1 j
  rw [divV, Fin.sum_univ_two, commute hφ.1 0 i, commute hφ.1 1 i,
    Vorticity.Dx_proj (testDx hφ 0).1, Vorticity.Dx_proj (testDx hφ 1).1,
    ← Pi.add_apply, ← Vorticity.Dx_add (h 0) (h 1), hz]
  simp [Dx]

def stressDx (F : Force) (i : Fin 2) : Force := fun x j => Dx i (fun y => F y j) x

/-- Differentiate by moving a derivative onto the compact test. Only
the given interior derivatives of U and F enter the integrations. -/
theorem Stokes.partial (h : Stokes Ω U F) (ho : IsOpen Ω)
    (hu : ContDiffOn ℝ (k+1 : ℕ) U Ω)
    (hf : ∀ j, ContDiffOn ℝ (k+1 : ℕ) (fun x => F x j) Ω) (i : Fin 2) :
    Stokes Ω (Dx i U) (stressDx F i) := by
  refine ⟨(diff ho hu i).continuousOn, fun j => (diff ho (hf j) i).continuousOn, ?_, ?_⟩
  · intro g hg
    have he (j : Fin 2) := parts_coordinate ho hu (testDx hg j) i j
    simp_rw [he, Vorticity.Dx_comm hg.1 i, Finset.sum_neg_distrib]
    rw [h.free _ (testDx hg i), neg_zero]
  · intro φ hφ hd
    have hv (j : Fin 2) := parts_dot ho hu (testDx (testDx hφ j) j) i
    have hs (j : Fin 2) := parts_dot ho (hf j) (testDx hφ j) i
    simp only [stressDx, hv, hs, fun j => commute (testDx hφ j).1 i j, commute hφ.1 i,
      ← neg_add, Finset.sum_neg_distrib]
    rw [h.momentum _ (testDx hφ i) (div_test hφ hd i), neg_zero]

private theorem half_of_one (ho : IsOpen Ω) (hu : ContDiffOn ℝ 1 U Ω) : LocalHalf Ω U := by
  intro x hx
  obtain ⟨K,S,hS,hK⟩ := (hu.contDiffAt (ho.mem_nhds hx)).exists_lipschitzOnWith
  have hr : (0:ℝ) < 1/2 := by norm_num
  let T := S ∩ Metric.ball x (1/2) ∩ Ω
  have ht : T ∈ 𝓝 x := inter_mem (inter_mem hS (Metric.ball_mem_nhds x hr)) (ho.mem_nhds hx)
  refine ⟨T,ht,inter_subset_right, ‖U x‖ + K, by positivity, fun y hy => ?_⟩
  have hxy : dist y x < 1/2 := hy.1.2
  have hk : (K : ℝ) ≤ ‖U x‖ + K := le_add_of_nonneg_left (norm_nonneg _)
  constructor
  · have h := (hK.dist_le_mul y hy.1.1 x (mem_of_mem_nhds hS)).trans
      (mul_le_of_le_one_right K.coe_nonneg (by linarith))
    rw [dist_eq_norm] at h
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add_left h _).trans (add_comm _ _).le)
  intro z hz
  have hxz : dist x z < 1/2 := by rw [dist_comm]; exact hz.1.2
  have h₁ : dist y z ≤ 1 := by linarith [dist_triangle y x z]
  have h₂ : dist y z ≤ Real.sqrt (dist y z) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right dist_nonneg h₁)
  rw [← dist_eq_norm]
  exact (hK.dist_le_mul y hy.1.1 z hz.1.1).trans (mul_le_mul hk h₂ dist_nonneg (by positivity))

private theorem of_partials (ho : IsOpen Ω) (hu : DifferentiableOn ℝ U Ω)
    (hd : ∀ i, ContDiffOn ℝ k (Dx i U) Ω) : ContDiffOn ℝ (k+1 : ℕ) U Ω := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨hu, by simp, ?_⟩
  have h₀ := (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight (hd 0)
  have h₁ := (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight (hd 1)
  refine (h₀.add h₁).congr fun x _ => ?_
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z.1 • axis 0 + z.2 • axis 1 := by ext <;> simp [axis]
  conv => lhs; arg 2; rw [hz]
  rw [map_add, map_smul, map_smul]
  rfl

/-- Higher order linear estimates derived by differentiating the system.
No derivatives of the velocity are assumed. -/
theorem Stokes.regularity (h : Stokes Ω U F) (hr : LinearRegularity) (ho : IsOpen Ω)
    (hf : ∀ j, ContDiffOn ℝ k (fun x => F x j) Ω) :
    ContDiffOn ℝ k U Ω ∧ Through Ω k U ∧
      ((∀ j, Through Ω k (fun x => F x j)) → ContDiffOn ℝ (k+1 : ℕ) U Ω) := by
  induction k generalizing U F with
  | zero =>
    have H := hr Ω ho U F h
    exact ⟨by simpa using h.velocity, H.1, fun hh => by simpa using H.2 hh⟩
  | succ k ih =>
    have hc (j) : ContDiffOn ℝ 1 (fun x => F x j) Ω := (hf j).of_le (by simp)
    have hu := (hr Ω ho U F h).2 (fun j => half_of_one ho (hc j))
    have hu₀ : ContDiffOn ℝ (0+1 : ℕ) U Ω := by simpa
    have hf₀ (j) : ContDiffOn ℝ (0+1 : ℕ) (fun x => F x j) Ω := by simpa using hc j
    have hd (i) := ih (h.partial ho hu₀ hf₀ i) (fun j => diff ho (hf j) i)
    have hl := ih h (fun j => lower (hf j))
    have hdU := hu.differentiableOn one_ne_zero
    refine ⟨of_partials ho hdU (fun i => (hd i).1), ?_, fun hh => ?_⟩
    · rw [Through]
      exact ⟨hl.2.1,fun i => (hd i).2.1⟩
    · refine of_partials ho hdU (fun i => (hd i).2.2 fun j => ?_)
      specialize hh j
      rw [Through] at hh
      exact hh.2 i

end Finn.StationaryBoost
