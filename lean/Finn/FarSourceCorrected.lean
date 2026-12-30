-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceRaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Divergence correction of the order-zero coefficient, and the drift
and diffusion of the subtracted mean. -/

/-- Spatial Bogovskii input on the fixed annulus. The output is taken
with zero extension. The equation is tested on the whole plane, so it
includes the boundary condition needed in the distributional identity. -/
structure Bogovskii (p : ℝ≥0∞) where
  solve : Scalar → Field
  cost : ℝ≥0∞
  finite : cost < ⊤
  spec : ∀ f, tsupport f ⊆ annulus → ZeroIntegral f → MemLp f p volume →
    DivPrimitive f (solve f) ∧ tsupport (solve f) ⊆ annulus ∧
    MemLp (solve f) p volume ∧ eLpNorm (solve f) p volume ≤ cost * eLpNorm f p volume

variable {p r S M N : ℝ≥0∞} {ζ ρ f : Scalar} {h : Speed} {v : Flow} {F : Stress}
  {ψ : ℝ → Scalar} {s D : ℝ}

def primitive (B : Bogovskii p) (ζ ρ : Scalar) (h : Speed) (v : Flow) (F : Stress) : Flow :=
  fun s => B.solve (b₀' ζ ρ h v F s)

theorem Bogovskii.component (B : Bogovskii p) (hf : Bound p f M) (hz : ZeroIntegral f)
    (i : Fin 2) : Bound p (fun y => B.solve f y i) (B.cost * M) := by
  obtain ⟨_, hs, hm, he⟩ := B.spec f hf.support hz hf.mem
  have hc : Continuous (fun z : Vec => z i) := by fun_prop
  have hm' := hc.comp_aestronglyMeasurable hm.aestronglyMeasurable
  have hp (y : Plane) : ‖B.solve f y i‖ ≤ ‖B.solve f y‖ := PiLp.norm_apply_le _ _
  refine ⟨?_, hm.of_le hm' (ae_of_all _ hp),
    (eLpNorm_mono hm' hp).trans (he.trans (mul_le_mul_right hf.le _))⟩
  refine (closure_minimal ?_ (isClosed_tsupport (B.solve f))).trans hs
  intro y hy
  by_contra hh
  exact hy (by simp [image_eq_zero_of_notMem_tsupport hh])

theorem Bound.zero (p M : ℝ≥0∞) : Bound p (0 : Scalar) M :=
  ⟨by simp, MemLp.zero, by simp⟩

theorem Bound.bump (hf : Bound p f M) (hr : UnitBump ρ) (hp : 1 ≤ p)
    {c : ℝ} (hc : ‖c‖ₑ ≤ ‖∫ y, f y‖ₑ) :
    Bound p (c • ρ) (bumpCost ρ p * M) := by
  apply (bump_bound hr c).weaken
  rw [bumpCost, mul_assoc, mul_comm ‖c‖ₑ]
  exact mul_le_mul_right (hc.trans (hf.mean hp)) _

theorem drift_bound (hq : Bound p (cutError ζ v ψ s) M) (hr : UnitBump ρ)
    (hp : 1 ≤ p) (hh : |h s| ≤ 1) (i : Fin 2) :
    Bound p (driftSource ρ (h s) (m ζ v ψ s) i) (bumpCost ρ p * M) := by
  by_cases hi : i = 0
  · have ha : ‖h s‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_eq_abs]
      exact hh
    have hb : ‖h s * m ζ v ψ s‖ₑ ≤ ‖m ζ v ψ s‖ₑ := by
      rw [eNorm_mul]
      exact mul_le_of_le_one_left' ha
    rw [hi]
    exact hq.bump hr hp hb
  · rw [show driftSource ρ (h s) (m ζ v ψ s) i = 0 by ext y; simp [driftSource, hi]]
    exact Bound.zero _ _

theorem diffusion_bound (hq : Bound p (cutError ζ v ψ s) M) (hr : UnitBump ρ)
    (hp : 1 ≤ p) (i j : Fin 2) :
    Bound p (diffusionSource ρ (m ζ v ψ s) i j) (bumpCost ρ p * M) := by
  by_cases hi : i = j
  · have hb : ‖-m ζ v ψ s‖ₑ ≤ ‖m ζ v ψ s‖ₑ := (eNorm_neg _).le
    have he : diffusionSource ρ (m ζ v ψ s) i j = (-m ζ v ψ s) • ρ := by
      ext y
      simp [diffusionSource, hi]
    rw [he]
    exact hq.bump hr hp hb
  · rw [show diffusionSource ρ (m ζ v ψ s) i j = 0 by ext y; simp [diffusionSource, hi]]
    exact Bound.zero _ _

/-- The coefficients that are independent of the tensor. -/
structure VelocityBounds (ζ ρ : Scalar) (v : Flow) (ψ : ℝ → Scalar) (s : ℝ)
    (p M : ℝ≥0∞) : Prop where
  error : Bound p (q' ζ ρ v ψ s) M
  meanZero : ZeroIntegral (q' ζ ρ v ψ s)
  second : ∀ i j, Bound p (b₂' ζ ρ v ψ i j s) M

/-- Only the first derivative coefficient needs the forcing slice. -/
structure StressBounds (ζ ρ : Scalar) (h : Speed) (v : Flow) (F : Stress)
    (ψ : ℝ → Scalar) (B : Flow) (s : ℝ) (p M : ℝ≥0∞) : Prop where
  centered : Bound p (b₀' ζ ρ h v F s) M
  meanZero : ZeroIntegral (b₀' ζ ρ h v F s)
  primitive : DivPrimitive (b₀' ζ ρ h v F s) (B s)
  first : ∀ i, Bound p (b₁' ζ ρ h v F ψ B i s) M

theorem VelocityBounds.weaken (hv : VelocityBounds ζ ρ v ψ s p M) (hle : M ≤ N) :
    VelocityBounds ζ ρ v ψ s p N :=
  ⟨hv.error.weaken hle, hv.meanZero, fun i j => (hv.second i j).weaken hle⟩

theorem StressBounds.weaken {B : Flow} (hf : StressBounds ζ ρ h v F ψ B s p M) (hle : M ≤ N) :
    StressBounds ζ ρ h v F ψ B s p N :=
  ⟨hf.centered.weaken hle, hf.meanZero, hf.primitive, fun i => (hf.first i).weaken hle⟩

theorem RawVelocity.correct (hv : RawVelocity ζ v ψ s p M) (hr : UnitBump ρ) (hp : 1 ≤ p) :
    VelocityBounds ζ ρ v ψ s p ((1 + bumpCost ρ p) * M) := by
  refine ⟨hv.error.center hr hp, centered_zero hr (hv.error.integrable hp), fun i j => ?_⟩
  rw [add_mul, one_mul]
  exact (hv.second i j).add (diffusion_bound hv.error hr hp i j) hp

theorem RawStress.correct (hf : RawStress ζ h v F s p M)
    (hq : Bound p (cutError ζ v ψ s) M) (hr : UnitBump ρ) (hp : 1 ≤ p)
    (hh : |h s| ≤ 1) (B : Bogovskii p) :
    StressBounds ζ ρ h v F ψ (primitive B ζ ρ h v F) s p
      ((1 + B.cost) * ((1 + bumpCost ρ p) * M)) := by
  have hb := hf.zero.center hr hp
  have hz := centered_zero hr (hf.zero.integrable hp)
  have hd := (B.spec _ hb.support hz hb.mem).1
  rw [add_mul, one_mul]
  refine ⟨hb.weaken le_self_add, hz, hd, fun i => ?_⟩
  have hi := (hf.first i).add (drift_bound hq hr hp hh i) hp
  exact (hi.weaken (show M + bumpCost ρ p * M ≤ (1 + bumpCost ρ p) * M by
    rw [add_mul, one_mul])).add (B.component hb hz i) hp

/-- The spatial constant depends only on the mask, bump, exponents,
stream Poincaré constant and divergence solver. -/
def cost (B : Bogovskii p) (ρ : Scalar) (D : ℝ) (r S : ℝ≥0∞) :=
  (1 + B.cost) * ((1 + bumpCost ρ p) * rawCost D p r S)

theorem cost_lt (B : Bogovskii p) (hr : UnitBump ρ) (he : Exponents p r)
    (hS : S < ⊤) : cost B ρ D r S < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨by simp, B.finite⟩)
    (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨by simp,
      bumpCost_lt hr he.one (he.le.trans_lt he.finite)⟩) (rawCost_lt he hS))

end Finn.FarSource
