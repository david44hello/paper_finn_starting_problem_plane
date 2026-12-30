-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceNorm

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.FarSource
open Vorticity

/-! Raw coefficients. Velocity and stream estimates are separated from
stress estimates so that q and the order-two term are available even at
times where no measurable representative of the tensor slice was given. -/

variable {ζ : Scalar} {h : Speed} {v : Flow} {F : Stress} {ψ : ℝ → Scalar}
  {s : ℝ} {p r S : ℝ≥0∞} {D : ℝ}

theorem measurable_U {u : Field} {μ : Measure Plane} (hu : AEStronglyMeasurable u μ)
    (i : Fin 2) : AEStronglyMeasurable (fun y => U (u y) i) μ := by
  have hc : Continuous (fun w : Vec => U w i) := by
    unfold U
    split_ifs <;> fun_prop
  exact hc.comp_aestronglyMeasurable hu

theorem measurable_A {G : Force} {μ : Measure Plane} (hG : AEStronglyMeasurable G μ)
    (i j : Fin 2) : AEStronglyMeasurable (fun y => A (G y) i j) μ :=
  (measurable_U ((continuous_apply j).comp_aestronglyMeasurable hG) i).neg

theorem measurable_curl {u : Field} {g : Scalar} {μ : Measure Plane}
    (hu : AEStronglyMeasurable u μ) (hg : ContDiff ℝ ∞ g) :
    AEStronglyMeasurable (fun y => curlTerm (u y) g y) μ := by
  have hm (i : Fin 2) := (measurable_U hu i).mul
    (smooth_Dx hg i).continuous.aestronglyMeasurable
  simp only [curlTerm, Fin.sum_univ_two]
  exact (hm 0).add (hm 1)

theorem measurable_b₀ (hz : Mask ζ) (hv : AEStronglyMeasurable (v s) (dx annulus))
    (hF : AEStronglyMeasurable (F s) (dx annulus)) :
    AEStronglyMeasurable (b₀ ζ h v F s) (dx annulus) := by
  have hm (i j : Fin 2) := (measurable_A hF i j).mul
    (smooth_Dx (smooth_Dx hz.smooth i) j).continuous.aestronglyMeasurable
  unfold b₀
  simp only [forceTerm, Fin.sum_univ_two]
  exact (measurable_curl hv (smooth_comm hz.smooth (h s))).add
    (((hm 0 0).add (hm 0 1)).add ((hm 1 0).add (hm 1 1)))

theorem measurable_b₁ (hz : Mask ζ) (hv : AEStronglyMeasurable (v s) (dx annulus))
    (hF : AEStronglyMeasurable (F s) (dx annulus)) (i : Fin 2) :
    AEStronglyMeasurable (b₁ ζ h v F i s) (dx annulus) := by
  have hm (j : Fin 2) := ((measurable_A hF i j).add (measurable_A hF j i)).mul
    (smooth_Dx hz.smooth j).continuous.aestronglyMeasurable
  have hu := (measurable_U hv i).mul
    (smooth_comm hz.smooth (h s)).continuous.aestronglyMeasurable
  unfold b₁
  simp only [Fin.sum_univ_two]
  exact ((hu.add (aestronglyMeasurable_const.mul
    (measurable_curl hv (smooth_Dx hz.smooth i)))).add ((hm 0).add (hm 1))).neg

/-- A common bound on the derivatives of one fixed mask. -/
structure Cutoff (ζ : Scalar) (D : ℝ) : Prop where
  mask : Mask ζ
  pos : 0 < D
  derivatives : ∀ y ∈ band, DerivativeBounds ζ y D

theorem exists_cutoff : ∃ ζ D, Cutoff ζ D := by
  obtain ⟨ζ, hz⟩ := exists_mask
  obtain ⟨D, hd, hy⟩ := hz.derivatives
  exact ⟨ζ, D, hz, hd, hy⟩

/-- The two exponents coincide for energy solutions. -/
structure Exponents (p r : ℝ≥0∞) : Prop where
  one : 1 ≤ p
  le : p ≤ r
  finite : r < ⊤

def rawCost (D : ℝ) (p r S : ℝ≥0∞) :=
  ENNReal.ofReal (6 * D) * (factor p r + factor p r * S + 1)

theorem rawCost_lt (he : Exponents p r) (hS : S < ⊤) : rawCost D p r S < ⊤ := by
  have hf := factor_lt he.one he.le he.finite
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hf, ENNReal.mul_lt_top hf hS⟩, by simp⟩)

/-- Bounds before centering. V is the annular velocity norm in exponent r. -/
structure RawVelocity (ζ : Scalar) (v : Flow) (ψ : ℝ → Scalar) (s : ℝ) (p M : ℝ≥0∞) : Prop where
  error : Bound p (cutError ζ v ψ s) M
  second : ∀ i j, Bound p (b₂ ζ v i j s) M

theorem raw_velocity (hc : Cutoff ζ D) (he : Exponents p r)
    (hv : MemLp (v s) r (dx annulus)) (hψ : MemLp (ψ s) r (dx annulus))
    (hS : eLpNorm (ψ s) r (dx annulus) ≤ S * eLpNorm (v s) r (dx annulus)) :
    RawVelocity ζ v ψ s p (rawCost D p r S * eLpNorm (v s) r (dx annulus)) := by
  let _ := finite_annulus
  have hd := hc.pos
  have hz := hc.mask
  have hu := hv.aestronglyMeasurable
  have hm : AEStronglyMeasurable (cutError ζ v ψ s) (dx annulus) :=
    (aestronglyMeasurable_const.mul (measurable_curl hu hz.smooth)).add
      (hψ.aestronglyMeasurable.mul (smooth_lap hz.smooth).continuous.aestronglyMeasurable)
  have hq := of_band (a := 6*D) (b := 6*D) he.one (hz.support_q (v s) (ψ s)) hm
    (hv.mono_exponent he.le) (hψ.mono_exponent he.le) (by positivity) (by positivity)
    (fun y hy => (bound_q (t := s) (v := v) (ψ := ψ s) (hc.derivatives y hy)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))))
  constructor
  · apply hq.weaken
    rw [← mul_add, rawCost, mul_assoc, add_mul]
    refine mul_le_mul_right (le_trans ?_ le_self_add) _
    rw [add_mul, mul_assoc (factor p r) S]
    exact add_le_add (change_exponent he.le hv)
      ((change_exponent he.le hψ).trans (mul_le_mul_right hS _))
  intro i j
  have hb : AEStronglyMeasurable (b₂ ζ v i j s) (dx annulus) :=
    (aestronglyMeasurable_const.mul (measurable_U hu i)).mul
      (smooth_Dx hz.smooth j).continuous.aestronglyMeasurable
  apply (of_band (a := 6*D) (b := 0) he.one (hz.support_b₂ v i j s) hb
    (hv.mono_exponent he.le) (hv.mono_exponent he.le) (by positivity) le_rfl ?_).weaken
  · rw [ENNReal.ofReal_zero, zero_mul, add_zero, rawCost, mul_assoc]
    exact mul_le_mul_right ((change_exponent he.le hv).trans
      (mul_le_mul_left (le_self_add.trans le_self_add) _)) _
  intro y hy
  rw [zero_mul, add_zero]
  exact (bound_b₂ (v := v) (t := s) (hc.derivatives y hy) i j).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

structure RawStress (ζ : Scalar) (h : Speed) (v : Flow) (F : Stress)
    (s : ℝ) (p M : ℝ≥0∞) : Prop where
  zero : Bound p (b₀ ζ h v F s) M
  first : ∀ i, Bound p (b₁ ζ h v F i s) M

theorem raw_stress (hc : Cutoff ζ D) (he : Exponents p r)
    (hh : |h s| ≤ 1) (hv : MemLp (v s) r (dx annulus))
    (hF : AEStronglyMeasurable (F s) (dx annulus))
    (hsize : MemLp (fun y => matrixSize (F s y)) p (dx annulus)) :
    RawStress ζ h v F s p
      (rawCost D p r S * (eLpNorm (v s) r (dx annulus) + tensorNorm annulus (F s) p)) := by
  let _ := finite_annulus
  have hd := hc.pos
  have hz := hc.mask
  have hu := hv.aestronglyMeasurable
  have cost : ENNReal.ofReal (6*D) * eLpNorm (v s) p (dx annulus) +
      ENNReal.ofReal (6*D) * tensorNorm annulus (F s) p ≤
      rawCost D p r S * (eLpNorm (v s) r (dx annulus) + tensorNorm annulus (F s) p) := by
    rw [← mul_add, rawCost, mul_assoc, mul_add (factor p r + factor p r * S + 1)]
    refine mul_le_mul_right (add_le_add ((change_exponent he.le hv).trans
      (mul_le_mul_left (le_self_add.trans le_self_add) _)) ?_) _
    exact le_mul_of_one_le_left' le_add_self
  have hmat (y : Plane) : 0 ≤ matrixSize (F s y) := Real.sqrt_nonneg _
  constructor
  · refine (of_band he.one (hz.support_b₀ h v F s) (measurable_b₀ hz hu hF)
      (hv.mono_exponent he.le) hsize (a := 6*D) (b := 6*D) (by positivity)
      (by positivity) ?_).weaken cost
    intro y hy
    rw [Real.norm_of_nonneg (hmat y), ← mul_add]
    exact (bound_b₀ hz (hc.derivatives y hy) hh).trans
      (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (norm_nonneg _) (hmat y)))
  intro i
  refine (of_band he.one (hz.support_b₁ h v F i s) (measurable_b₁ hz hu hF i)
    (hv.mono_exponent he.le) hsize (a := 6*D) (b := 6*D) (by positivity)
    (by positivity) ?_).weaken cost
  intro y hy
  rw [Real.norm_of_nonneg (hmat y)]
  exact (bound_b₁ (hc.derivatives y hy) hh i).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (hmat y)))

end Finn.FarSource
