-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StationaryInterior

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryBoost

/-! Local Hölder bounds for the columns of the stress. Use the same
constant for the supremum and the two-point estimate on a neighborhood.
The constants may depend on the center and on the derivative. -/

def LocalHalf (Ω : Set Plane) (u : Field) : Prop :=
  ∀ x ∈ Ω, ∃ S ∈ 𝓝 x, S ⊆ Ω ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S,
    ‖u y‖ ≤ C ∧ ∀ z ∈ S, ‖u y - u z‖ ≤ C * Real.sqrt (dist y z)

/-- Hölder bounds on all iterated partial derivatives up to order k.
We impose classical differentiability separately via ContDiffOn. -/
def Through (Ω : Set Plane) : ℕ → Field → Prop
  | 0, u => LocalHalf Ω u
  | k+1, u => Through Ω k u ∧ ∀ i, Through Ω k (Dx i u)

variable {Ω : Set Plane} {k : ℕ} {u v : Field}

theorem LocalHalf.add (hu : LocalHalf Ω u) (hv : LocalHalf Ω v) : LocalHalf Ω (u + v) := by
  intro x hx
  obtain ⟨S,hS,hSo,C,hC,hc⟩ := hu x hx
  obtain ⟨T,hT,_,D,hD,hd⟩ := hv x hx
  refine ⟨S ∩ T, inter_mem hS hT, inter_subset_left.trans hSo, C + D, add_nonneg hC hD,
    fun y hy => ⟨(norm_add_le _ _).trans (add_le_add (hc y hy.1).1 (hd y hy.2).1),
    fun z hz => ?_⟩⟩
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hc y hy.1).2 z hz.1) ((hd y hy.2).2 z hz.2))

theorem LocalHalf.column (hu : LocalHalf Ω u) (hv : LocalHalf Ω v) (j : Fin 2) :
    LocalHalf Ω (fun x => tensor u v x j) := by
  intro x hx
  obtain ⟨S,hS,hSo,C,hC,hc⟩ := hu x hx
  obtain ⟨T,hT,_,D,hD,hd⟩ := hv x hx
  have hp := mul_nonneg hD hC
  refine ⟨S ∩ T, inter_mem hS hT, inter_subset_left.trans hSo, D*C + D*C,
    add_nonneg hp hp, fun y hy => ?_⟩
  have hby := (PiLp.norm_apply_le (v y) j).trans (hd y hy.2).1
  constructor
  · change ‖v y j • u y‖ ≤ _
    rw [norm_smul]
    exact (mul_le_mul hby (hc y hy.1).1 (norm_nonneg _) hD).trans (le_add_of_nonneg_right hp)
  intro z hz
  have he : tensor u v y j - tensor u v z j =
      (v y j) • (u y - u z) + ((v y - v z) j) • u z := by
    simp only [tensor, PiLp.sub_apply, sub_smul, smul_sub]
    abel
  have hdiff := (PiLp.norm_apply_le (v y - v z) j).trans ((hd y hy.2).2 z hz.2)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact (add_le_add (mul_le_mul hby ((hc y hy.1).2 z hz.1) (norm_nonneg _) hD)
    (mul_le_mul hdiff (hc z hz.1).1 (norm_nonneg _) (by positivity))).trans (by ring_nf; exact le_rfl)

theorem Through.congr (hu : Through Ω k u) (ho : IsOpen Ω) (he : EqOn v u Ω) :
    Through Ω k v := by
  induction k generalizing u v with
  | zero =>
    intro x hx
    obtain ⟨S,hS,hSo,C,hC,h⟩ := hu x hx
    refine ⟨S,hS,hSo,C,hC,fun y hy => ⟨?_,fun z hz => ?_⟩⟩
    · rw [he (hSo hy)]
      exact (h y hy).1
    · rw [he (hSo hy), he (hSo hz)]
      exact (h y hy).2 z hz
  | succ k ih =>
    rw [Through] at hu ⊢
    refine ⟨ih hu.1 he, fun i => ih (hu.2 i) (fun x hx => ?_)⟩
    have h : v =ᶠ[𝓝 x] u := eventually_of_mem (ho.mem_nhds hx) fun _ hy => he hy
    simp [Dx, h.fderiv_eq]

theorem Through.const (ho : IsOpen Ω) (k : ℕ) (c : Vec) : Through Ω k (fun _ => c) := by
  induction k generalizing c with
  | zero =>
    intro x hx
    refine ⟨Ω,ho.mem_nhds hx,Subset.rfl,‖c‖,norm_nonneg _,fun y _ => ⟨le_rfl,fun z _ => ?_⟩⟩
    rw [sub_self, norm_zero]
    positivity
  | succ k ih =>
    rw [Through]
    refine ⟨ih c,fun i => ?_⟩
    rw [show Dx i (fun _ => c) = (fun _ => (0 : Vec)) from funext fun x => by simp [Dx]]
    exact ih 0

theorem lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    (hf : ContDiffOn ℝ (k+1 : ℕ) f Ω) : ContDiffOn ℝ k f Ω :=
  hf.of_le (by simp)

theorem diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    (ho : IsOpen Ω) (hf : ContDiffOn ℝ (k+1 : ℕ) f Ω) (i : Fin 2) :
    ContDiffOn ℝ k (Dx i f) Ω :=
  (hf.fderiv_of_isOpen ho (m := k) (by simp)).clm_apply contDiffOn_const

theorem differentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    (ho : IsOpen Ω) (hf : ContDiffOn ℝ (k+1 : ℕ) f Ω) {x : Plane} (hx : x ∈ Ω) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

theorem Through.add (hu : Through Ω k u) (hv : Through Ω k v) (ho : IsOpen Ω)
    (hcu : ContDiffOn ℝ k u Ω) (hcv : ContDiffOn ℝ k v Ω) : Through Ω k (u + v) := by
  induction k generalizing u v with
  | zero => exact LocalHalf.add hu hv
  | succ k ih =>
    rw [Through] at hu hv ⊢
    refine ⟨ih hu.1 hv.1 (lower hcu) (lower hcv),fun i =>
      (ih (hu.2 i) (hv.2 i) (diff ho hcu i) (diff ho hcv i)).congr ho ?_⟩
    intro x hx
    rw [Dx, fderiv_add (differentiable ho hcu hx) (differentiable ho hcv hx)]
    rfl

theorem column_smooth (hu : ContDiffOn ℝ k u Ω) (hv : ContDiffOn ℝ k v Ω) (j : Fin 2) :
    ContDiffOn ℝ k (fun x => tensor u v x j) Ω :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hv).smul hu

theorem Through.column (hu : Through Ω k u) (hv : Through Ω k v) (ho : IsOpen Ω)
    (hcu : ContDiffOn ℝ k u Ω) (hcv : ContDiffOn ℝ k v Ω) (j : Fin 2) :
    Through Ω k (fun x => tensor u v x j) := by
  induction k generalizing u v with
  | zero => exact LocalHalf.column hu hv j
  | succ k ih =>
    rw [Through] at hu hv ⊢
    refine ⟨ih hu.1 hv.1 (lower hcu) (lower hcv),fun i => ?_⟩
    have h₁ := ih (hu.2 i) hv.1 (diff ho hcu i) (lower hcv)
    have h₂ := ih hu.1 (hv.2 i) (lower hcu) (diff ho hcv i)
    refine (h₁.add h₂ ho (column_smooth (diff ho hcu i) (lower hcv) j)
      (column_smooth (lower hcu) (diff ho hcv i) j)).congr ho ?_
    intro x hx
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
      (differentiable ho hcv hx).hasFDerivAt
    have hd := (hp.smul (differentiable ho hcu hx).hasFDerivAt).fderiv
    change fderiv ℝ (((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ v) • u) x (axis i) = _
    rw [hd]
    rfl

end Finn.StationaryBoost
