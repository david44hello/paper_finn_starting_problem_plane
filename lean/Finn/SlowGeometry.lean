-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields
public import Finn.Dilation
public import Finn.SpatialScale

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SlowGeometry

open scoped ContDiff

theorem boundary_scale {K : Set Plane} {a : ℝ} (ha : 0 < a) :
    (∀ x ∈ Kᶜ, a • x ∈ exterior K a) ∧
    (∀ x ∈ closure Kᶜ, a • x ∈ closure (exterior K a)) ∧
    (∀ x ∈ frontier Kᶜ, a • x ∈ frontier (exterior K a)) := by
  have hc : Continuous (fun x : Plane => a • x) := by
    fun_prop
  have hm : MapsTo (fun x : Plane => a • x) Kᶜ (exterior K a) := by
    intro x hx
    change a • x ∉ (fun y : Plane => a • y) '' K
    rintro ⟨y, hy, heq⟩
    change a • y = a • x at heq
    have hyx : y = x := by
      simpa only [inv_smul_smul₀ ha.ne'] using
        congrArg (fun z : Plane => a⁻¹ • z) heq
    exact hx (hyx ▸ hy)
  have hm' : MapsTo (fun x : Plane => a • x) (Kᶜ)ᶜ (exterior K a)ᶜ := by
    unfold exterior
    rw [compl_compl, compl_compl]
    intro x hx
    exact ⟨x, hx, rfl⟩
  refine ⟨fun _ hx => hm hx, fun _ hx => hm.closure hc hx, ?_⟩
  intro x hx
  rw [frontier_eq_closure_inter_closure] at hx ⊢
  exact ⟨hm.closure hc hx.1, hm'.closure hc hx.2⟩

private theorem memLp_force_iff {f : Force} {μ : Measure Plane} :
    MemLp f 2 μ ↔ AEStronglyMeasurable f μ ∧ eLpNorm f 2 μ < ⊤ := by
  by_cases hm : AEStronglyMeasurable f μ <;>
    simp [MemLp, inhmgELpNorm, hm]

theorem gradient_scale {K : Set Plane} (hK : Body K) {a : ℝ} (ha : 0 < a)
    {U : Field} (hU : Steady (exterior K a) U) :
    MemLp (grad (fun x : Plane => a • (e₁ + U (a • x)))) 2 (dx Kᶜ) := by
  have hc : Continuous (fun x : Plane => a • x) := by
    fun_prop
  have hopen : IsOpen (exterior K a) :=
    (hK.2.2.1.image hc).isClosed.isOpen_compl
  have hgrad : MemLp (grad U) 2 (dx (exterior K a)) :=
    hU.2.2.2.2.1
  obtain ⟨hgrad_meas, hgrad_fin⟩ := memLp_force_iff.mp hgrad
  have hmem : MemLp (fun x : Plane => grad U (a • x)) 2 (dx Kᶜ) := by
    apply memLp_force_iff.mpr
    refine ⟨?_, ?_⟩
    · have hm : AEStronglyMeasurable (grad U)
          (Measure.map (fun x : Plane => a • x) (dx Kᶜ)) := by
        rw [Dilation.dilation_measure K ha]
        rcases hgrad_meas with ⟨g, hg, heq⟩
        refine ⟨g, hg, ?_⟩
        unfold Filter.EventuallyEq at heq ⊢
        rw [ae_iff] at heq ⊢
        rw [smul_apply, heq, smul_zero]
      exact hm.comp_measurable hc.measurable
    · rw [Dilation.dilation_norm K ha (grad U) 2]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgrad_fin
  have heq :
      (a ^ 2 • (fun x : Plane => grad U (a • x))) =ᵐ[dx Kᶜ]
        grad (fun x : Plane => a • (e₁ + U (a • x))) := by
    unfold dx
    filter_upwards [ae_restrict_mem hK.2.2.1.isClosed.measurableSet.compl] with x hx
    have hy : a • x ∈ exterior K a := (boundary_scale ha).1 x hx
    have hu : DifferentiableAt ℝ U (a • x) :=
      (hU.1.differentiableOn (by simp) _ hy).differentiableAt (hopen.mem_nhds hy)
    have hdil : DifferentiableAt ℝ (fun y : Plane => a • y) x :=
      differentiableAt_id.const_smul a
    have hcomp : DifferentiableAt ℝ (fun y : Plane => U (a • y)) x :=
      hu.comp x hdil
    have hd : HasFDerivAt (fun y : Plane => a • (e₁ + U (a • y)))
        (a • fderiv ℝ (fun y : Plane => U (a • y)) x) x :=
      (hcomp.hasFDerivAt.const_add e₁).const_smul a
    funext i
    change (a ^ 2) • Dx i U (a • x) =
      Dx i (fun y : Plane => a • (e₁ + U (a • y))) x
    rw [pow_two, ← smul_smul, ← SpatialScale.derivative_dilate U ha i x]
    unfold Dx
    rw [hd.fderiv]
    rfl
  exact (memLp_congr_ae heq).mp (hmem.const_smul (a ^ 2))

theorem limit_scale {a : ℝ} (ha : 0 < a) {U : Field} (hU : Tendsto U (comap radius atTop) (𝓝 0)) :
    Tendsto (fun x : Plane => a • (e₁ + U (a • x))) (comap radius atTop) (𝓝 (a • e₁)) := by
  have hr (x : Plane) : radius (a • x) = a * radius x := by
    change Real.sqrt ((a * x.1) ^ 2 + (a * x.2) ^ 2) =
      a * Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
  have hd : Tendsto (fun x : Plane => a • x)
      (comap radius atTop) (comap radius atTop) := by
    rw [tendsto_comap_iff]
    simp only [Function.comp_def, hr]
    have ht : Tendsto radius (comap radius atTop) atTop :=
      tendsto_comap
    exact ht.const_mul_atTop ha
  have ht : Tendsto (fun x : Plane => e₁ + U (a • x))
      (comap radius atTop) (𝓝 (e₁ + 0)) :=
    tendsto_const_nhds.add (hU.comp hd)
  rw [add_zero] at ht
  exact tendsto_const_nhds.smul ht

end Finn.SlowGeometry
