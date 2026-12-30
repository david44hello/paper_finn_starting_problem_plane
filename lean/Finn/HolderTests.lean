-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! From scalar tests to a Bochner integral. Separability of the fractional
domain lets us choose countably many separating smooth tests. Their scalar
time integrands are measurable by the tested mild formula itself. -/

variable {Ω : Set Plane} {f g : Field} {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Scalar tests against all smooth compact vector fields distinguish
the spatial a.e. classes, also on the unbounded exterior. -/
theorem ae_of_tests (ho : IsOpen Ω) (hf : LocallyIntegrable f (dx Ω))
    (hg : LocallyIntegrable g (dx Ω))
    (hh : ∀ φ : Field, SmoothTest Ω φ → pairing Ω f φ = pairing Ω g φ) :
    f =ᵐ[dx Ω] g := by
  have he : ∀ᵐ y ∂dx Ω, y ∈ Ω → (f - g) y = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hf.sub hg).locallyIntegrableOn _)
    intro φ hφ hc hs
    have hi := hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have hj := hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub hi hj,sub_eq_zero]
    apply ext_inner_left ℝ
    intro c
    rw [← integral_inner hi, ← integral_inner hj]
    have ht : SmoothTest Ω (fun y => φ y • c) :=
      ⟨hφ.smul contDiff_const, hc.smul_right, (tsupport_smul_subset_left φ (fun _ => c)).trans hs⟩
    simpa only [pairing,inner_smul_right,real_inner_comm c] using hh _ ht
  filter_upwards [he, ae_restrict_mem ho.measurableSet] with y hy hm
  exact sub_eq_zero.mp (hy hm)

/-- A continuous family of scalar observations that separates points
of a separable Banach space detects strong measurability. -/
theorem strongly_of_tests {ι : Type} (L : ι → X →L[ℝ] ℝ)
    (hsep : ∀ x y, (∀ i, L i x = L i y) → x = y)
    {μ : Measure ℝ} {F : ℝ → X} (hm : ∀ i, AEMeasurable (fun r => L i (F r)) μ) :
    AEStronglyMeasurable F μ := by
  let U (i : ι) := {p : X × X | L i p.1 ≠ L i p.2}
  have ho (i) : IsOpen (U i) :=
    isOpen_ne_fun ((L i).continuous.comp continuous_fst) ((L i).continuous.comp continuous_snd)
  obtain ⟨I,hI,hU⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  let : Countable I := hI.to_subtype
  let A : X → (I → ℝ) := fun x i => L i x
  have hc : Continuous A := continuous_pi fun i => (L i).continuous
  have hi : Function.Injective A := by
    intro x y he
    apply hsep
    intro j
    by_contra hn
    have hxy : (x,y) ∈ ⋃ i, U i := mem_iUnion.mpr ⟨j,hn⟩
    rw [← hU] at hxy
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hxy
    exact hp (congrFun he ⟨i,hi⟩)
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  apply AEMeasurable.aestronglyMeasurable
  rw [← (hc.measurableEmbedding hi).aemeasurable_comp_iff]
  exact aemeasurable_pi_iff.mpr fun i => hm i

theorem holderOn_of_dist {A : Type} [MetricSpace A] {B : Type} [MetricSpace B]
    {C : ℝ} (hC : 0 ≤ C) {u : A → B} {S : Set A}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (u x) (u y) ≤ C * dist x y ^ (1/8:ℝ)) :
    HolderOnWith ⟨C,hC⟩ (1/8) u S := by
  intro x hx y hy
  apply (ENNReal.toReal_le_toReal (edist_ne_top _ _) (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (edist_ne_top _ _)))).mp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← dist_edist, ← dist_edist,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  exact h x hx y hy

/-- Embedding of the lower fractional domain into bounded Hölder fields.
Evaluations away from the closed exterior have no significance. The
exponent 1/8 is strictly below 2(1/4) - 2/8. -/
structure View (Ω : Set Plane) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  ev : Plane → Y →L[ℝ] Vec
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ w y, y ∈ closure Ω → ‖ev y w‖ ≤ C * ‖w‖
  space : ∀ w x, x ∈ closure Ω → ∀ y, y ∈ closure Ω →
    dist (ev x w) (ev y w) ≤ C * ‖w‖ * dist x y ^ (1/8:ℝ)
  inj : ∀ v w, (fun y => ev y v) =ᵐ[dx Ω] (fun y => ev y w) → v = w

namespace View

variable (V : View Ω Y)

def field (w : Y) : Field := fun y => V.ev y w

theorem mem (ho : IsOpen Ω) (w : Y) : MemLp (V.field w) ⊤ (dx Ω) := by
  have hc : HolderOnWith (⟨V.C * ‖w‖,mul_nonneg V.nonneg (norm_nonneg _)⟩ : ℝ≥0)
      (1/8) (V.field w) Ω := by
    apply holderOn_of_dist
    intro x hx y hy
    exact V.space w x (subset_closure hx) y (subset_closure hy)
  refine memLp_top_of_bound ((hc.continuousOn (by norm_num)).aestronglyMeasurable
    ho.measurableSet) (V.C * ‖w‖) ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  exact V.bound w _ (subset_closure hy)

def testMap (ho : IsOpen Ω) (g : Field) (hg : SmoothTest Ω g) : Y →L[ℝ] ℝ := by
  have hm : MemLp g 1 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  let L : Y →ₗ[ℝ] ℝ :=
    { toFun := fun w => pairing Ω (V.field w) g
      map_add' := by
        intro u v
        simp only [pairing, field, map_add, inner_add_left]
        exact integral_add (Finn.Tested.integrable_inner (V.mem ho u) hm)
          (Finn.Tested.integrable_inner (V.mem ho v) hm)
      map_smul' := by
        intro r v
        simp [pairing,field,inner_smul_left,integral_const_mul] }
  refine L.mkContinuous (V.C * ∫ y, ‖g y‖ ∂dx Ω) fun w => ?_
  have hi := (memLp_one_iff_integrable.mp hm).norm
  have hbound : ∀ᵐ y ∂dx Ω, ‖inner ℝ (V.field w y) (g y)‖ ≤ V.C * ‖w‖ * ‖g y‖ := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (V.bound w y (subset_closure hy)) (norm_nonneg _))
  refine (norm_integral_le_of_norm_le (hi.const_mul (V.C * ‖w‖)) hbound).trans_eq ?_
  rw [integral_const_mul,mul_right_comm]

@[simp] theorem testMap_apply (ho : IsOpen Ω) (g : Field) (hg : SmoothTest Ω g) (w : Y) :
    V.testMap ho g hg w = pairing Ω (V.field w) g := rfl

theorem unique (ho : IsOpen Ω) (v w : Y)
    (h : ∀ g : Field, SmoothTest Ω g → pairing Ω (V.field v) g = pairing Ω (V.field w) g) :
    v = w := by
  have : IsLocallyFiniteMeasure (dx Ω) := by unfold dx; infer_instance
  exact V.inj _ _ (ae_of_tests ho ((V.mem ho v).locallyIntegrable le_top)
    ((V.mem ho w).locallyIntegrable le_top) h)

theorem strongly (ho : IsOpen Ω) (j : X →L[ℝ] Y) (hj : Function.Injective j)
    {μ : Measure ℝ} {F : ℝ → X}
    (hm : ∀ g : Field, SmoothTest Ω g →
      AEMeasurable (fun r => pairing Ω (V.field (j (F r))) g) μ) :
    AEStronglyMeasurable F μ := by
  let L (g : {g : Field // SmoothTest Ω g}) := (V.testMap ho g g.property).comp j
  refine strongly_of_tests L ?_ fun i => hm i i.property
  intro x y he
  exact hj (V.unique ho _ _ fun g hg => he ⟨g,hg⟩)

end View
end Finn.Holder
