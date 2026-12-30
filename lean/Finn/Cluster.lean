-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Entire
public import Finn.Reduction
public import Finn.Geometry
public import Finn.Far

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-! Passage from the entire limit to a steady solution. The finiteness
of the Dirichlet integral is separated from local regularity. -/

open scoped ContDiff

def SmoothStationary (Ω : Set Plane) (U : Field) : Prop :=
  ContDiffOn ℝ ∞ U Ω ∧ ContinuousOn U (closure Ω) ∧
  (∀ y ∈ frontier Ω, U y = -e₁) ∧
  Tendsto U (comap radius atTop) (𝓝 0) ∧
  ∃ π : Plane → ℝ, ContDiffOn ℝ ∞ π Ω ∧ ∀ y ∈ Ω, divV U y = 0 ∧
    ∀ i, Dx 0 U y i - lap U y i +
      (∑ j, Dx j (fun z => tensor U U z j) y i) + Dx i π y = 0

def BoundedContinuous (Ω : Set Plane) (U : Field) : Prop :=
  ContinuousOn U (closure Ω) ∧ ∃ M : ℝ, ∀ y ∈ Ω, ‖U y‖ ≤ M

def StationaryRegularity (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a, ∀ u : Flow, Entire K T E a u → BoundedContinuous (exterior K a) (u 0) →
    (∀ t, u t =ᵐ[dx (exterior K a)] u 0) →
    ∃ U, SmoothStationary (exterior K a) U ∧ u 0 =ᵐ[dx (exterior K a)] U

/-- Localized testing estimates used to prove finite Dirichlet integral.
Here d is the L² norm of the localized Laplacian of the stream function.
The last inequality retains the dependence on d before absorption. -/
def DirichletTests (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ U, SmoothStationary (exterior K a) U →
    sizeX (exterior K a) U < ⊤ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ 2, ∃ d : ℝ, 0 ≤ d ∧
      d^2 ≤ C * (d+1) ∧
      eLpNorm (grad U) 2 (dx (exterior K a ∩ disk R)) ≤ ENNReal.ofReal (d+C)

def KorobkovRen (K : Set Plane) : Prop :=
  ∃ a' : ℝ, 0 < a' ∧ ∀ a ∈ Ioc 0 a', ∀ U V,
    Steady (exterior K a) U → Steady (exterior K a) V →
      V =ᵐ[dx (exterior K a)] U

/-- The choice of a solenoidal lift does not change the zero-trace class. -/
def LiftInvariant (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ E E', Lift E → Lift E' → ∀ h, Start h →
    ∀ v, WeakSolution (exterior K a) E h 0 v → WeakSolution (exterior K a) E' h 0 v

theorem size_at {Ω : Set Plane} {v : Flow} {e : ℝ}
    (h : flowSize Ω v ≤ ENNReal.ofReal e) (t : ℝ) : sizeX Ω (v t) ≤ ENNReal.ofReal e :=
  (le_iSup (fun s => sizeX Ω (v s)) t).trans h

/-- Exhaustion of the exterior by concentric discs in the physical radius. -/
theorem dirichlet_of_tests {K : Set Plane} (h : DirichletTests K) {a : ℝ}
    (ha : a ∈ Ioc (0:ℝ) (1/4)) {U : Field} (hU : SmoothStationary (exterior K a) U)
    (hsize : sizeX (exterior K a) U < ⊤) : Steady (exterior K a) U := by
  obtain ⟨C,hC,hR⟩ := h a ha U hU hsize
  have hbound (n : ℕ) : eLpNorm (grad U) 2 (dx (exterior K a ∩ disk (n+2))) ≤
      ENNReal.ofReal (3*C+1) := by
    obtain ⟨d,hd,hd₂,hgrad⟩ := hR (n+2) (by simp)
    refine hgrad.trans (ENNReal.ofReal_le_ofReal ?_)
    by_contra! hbad
    nlinarith [mul_nonneg (show 0 ≤ d-2*C-1 by linarith) (show 0 ≤ d+C by linarith)]
  have hcover : (⋃ n : ℕ, exterior K a ∩ disk (n+2)) = exterior K a := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hm⟩ := mem_iUnion.mp hy
      exact hm.1
    · intro hy
      obtain ⟨n,hn⟩ := exists_nat_gt (radius y)
      exact mem_iUnion.mpr ⟨n,hy, by change radius y < (n:ℝ)+2; linarith⟩
  refine ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, ?_, hU.2.2.2.2⟩
  have hmono : Monotone (fun n : ℕ => exterior K a ∩ disk (n+2)) := by
    intro i j hij y hy
    exact ⟨hy.1, lt_of_lt_of_le hy.2 (add_le_add_left (by exact_mod_cast hij : (i:ℝ) ≤ j) 2)⟩
  have hm (n : ℕ) : AEStronglyMeasurable (grad U) (dx (exterior K a ∩ disk (n+2))) :=
    aestronglyMeasurable_of_eLpNorm_lt_top ((hbound n).trans_lt ENNReal.ofReal_lt_top)
  have hglobal : AEStronglyMeasurable (grad U) (dx (exterior K a)) := by
    unfold dx
    rw [← hcover, aestronglyMeasurable_iUnion_iff]
    exact hm
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0)]
  have hsq {μ : Measure Plane} (h : AEStronglyMeasurable (grad U) μ) :
      eLpNorm (grad U) 2 μ ^ 2 = ∫⁻ y, ‖grad U y‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2:ℝ≥0) ≠ 0) h
  have hsqfin : eLpNorm (grad U) 2 (dx (exterior K a)) ^ 2 < ⊤ := by
    rw [hsq hglobal]
    unfold dx
    rw [← hcover, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    refine lt_of_le_of_lt (b := (ENNReal.ofReal (3*C+1))^2) (iSup_le fun n => ?_) (by finiteness)
    exact (hsq (hm n)).symm.le.trans (pow_le_pow_left (hbound n) 2)
  exact lt_of_not_ge (fun htop => by rw [top_le_iff.mp htop] at hsqfin; simp at hsqfin)

end Finn
