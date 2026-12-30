-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceVelocity
public import Finn.FarSourceCoefficients
public import Finn.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Lemma 5 through the construction of the positive-order sources. -/

variable {K : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
  {ζ ρ : Scalar} {ψ : ℝ → Scalar} {D : ℝ} {p r S C : ℝ≥0∞}

theorem System.weaken {I : Set ℝ} {h : Speed} {v B : Flow} {F : Stress} {C' : ℝ≥0∞}
    (hs : System I ζ ρ h v F ψ B p r C) (hle : C ≤ C') : System I ζ ρ h v F ψ B p r C' := by
  refine ⟨hs.toEquations, fun s hi => (hs.velocity s hi).weaken (mul_le_mul_left hle _), ?_⟩
  filter_upwards [hs.stress] with s h using fun hi => (h hi).weaken (mul_le_mul_left hle _)

theorem fixed_data (B : Bogovskii p) (he : Exponents p r) (hS : S < ⊤) :
    ∃ ζ ρ D, Cutoff ζ D ∧ UnitBump ρ ∧ ∃ C : ℝ, 0 < C ∧
      cost B ρ D r S ≤ ENNReal.ofReal C := by
  obtain ⟨ζ, D, hc⟩ := exists_cutoff
  obtain ⟨ρ, hr⟩ := exists_unitBump
  have hf := cost_lt (D := D) B hr he hS
  exact ⟨ζ, ρ, D, hc, hr, (cost B ρ D r S).toReal + 1, by positivity,
    (ENNReal.ofReal_toReal hf.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))⟩

theorem six_three : Exponents 3 6 := by constructor <;> norm_num
theorem six_four : Exponents 4 6 := by constructor <;> norm_num

/-- In addition to the tested equations and slice estimates, this retains
the exterior Duhamel law and the bounds ready for a fixed-time convolution. -/
structure LinearResult (K : Set Plane) (T : Evolution) (E : Field) (P : Trajectory)
    (ζ ρ : Scalar) (ψ : ℝ → Scalar) (B : Flow) (C : ℝ≥0∞) : Prop
    extends System P.I ζ ρ P.h P.v P.F ψ B 3 6 C where
  duhamel : P.Duhamel K T E
  momentum : Momentum (exterior K P.a) P.I P.h P.v P.F
  four : ∀ s ∈ P.I, MemLp (cutVelocity ζ P.v ψ s) 4 volume
  uniformFour : ∀ t, P.annulus t < ⊤ →
    (⨆ s ∈ P.I ∩ Iic t, eLpNorm (cutVelocity ζ P.v ψ s) 4 volume) < ⊤
  pastBounds : ∀ t ∈ P.I,
    (coefficients ζ ρ P.h P.v P.F ψ B).Past t C (P.annulus t) (P.Z K)

theorem solution (hK : Body K) (hp : P.Solution K T E)
    (hm : Momentum (exterior K P.a) P.I P.h P.v P.F)
    (hc : Cutoff ζ D) (hr : UnitBump ρ) (B : Bogovskii 3) (hS : S < ⊤)
    (hs : ∀ s ∈ P.I, Potential 6 S (P.v s) (ψ s))
    (hv : ∀ s ∈ P.I, MemLp (P.v s) 6 (dx annulus))
    (hle : cost B ρ D 6 S ≤ C) :
    LinearResult K T E P ζ ρ ψ (primitive B ζ ρ P.h P.v P.F) C := by
  have ho := outside_exterior hK hp.1
  have hh (s : ℝ) (_ : s ∈ P.I) : |P.h s| ≤ 1 := by
    have ha := Weak.drive_bounds hp.2.2.1 s
    rw [abs_of_nonneg ha.1]
    exact ha.2
  have sys := (system hc hr six_three hS B hm ho (Tested.measurable_exterior hK _)
    (by norm_num : (1 : ℝ≥0∞) ≤ 4) (fun _ => Tested.velocity_memLp hp)
    hh hs hv (stress_slices hK hp)).weaken hle
  have hf (s : ℝ) (hi : s ∈ P.I) := tilde_le hc.mask ho (Tested.measurable_exterior hK _)
    six_four (Tested.velocity_memLp hp hi)
    ((hs s hi).mem (by norm_num) hS (hv s hi)) (hs s hi)
  refine ⟨sys, hp.2.2.2.2.2.2.2.2, hm, fun s hi => (hf s hi).1, ?_,
    fun _ => sys.past hK hp⟩
  intro t ht
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hp.2.2.2.2.2.2.1,
    ENNReal.mul_lt_top (rotationCost_lt hc.mask six_four hS) ht⟩)
  refine iSup₂_le fun s hi => (hf s hi.1).2.trans (add_le_add ?_
    (mul_le_mul_right (annulus_le P hi.1 hi.2) _))
  exact le_biSup (fun s => eLpNorm (P.v s) 4 (dx (exterior K P.a))) hi.1

/-- Uniform version using the annular stream data of Finn.Vorticity.
The mask, bump and positive real constant are chosen before the body,
solution, stream, and terminal time. -/
theorem lemma5 (B : Bogovskii 3) (hS : S < ⊤) :
    ∃ ζ ρ, ∃ C : ℝ, 0 < C ∧ ∀ {K T E} {P : Trajectory}, Body K → P.Solution K T E →
      Momentum (exterior K P.a) P.I P.h P.v P.F →
      ∀ ψ : ℝ → Scalar, (∀ s ∈ P.I, AnnularStream (P.v s) (ψ s) S) →
        LinearResult K T E P ζ ρ ψ (primitive B ζ ρ P.h P.v P.F) (ENNReal.ofReal C) := by
  obtain ⟨ζ, ρ, D, hc, hr, C, hC, hle⟩ := fixed_data B six_three hS
  refine ⟨ζ, ρ, C, hC, ?_⟩
  intro K T E P hK hp hm ψ hs
  exact solution hK hp hm hc hr B hS
    (fun s hi => ⟨(hs s hi).localψ, (hs s hi).parts, (hs s hi).poincare⟩)
    (fun s hi => (hs s hi).sixth) hle

/-- With window smoothing, the stream input needs no L⁶ membership
hypothesis. The window proof uses the Duhamel law of the solution. -/
theorem of_smoothing {Q : Window.Projection} (hK : Body K) (hE : Lift E)
    (hw : Window K T) (hq : Window.Helmholtz K Q) (hid : Smoothing.Projected K T Q)
    (B : Bogovskii 3) (hS : S < ⊤) :
    ∃ ζ ρ, ∃ C : ℝ, 0 < C ∧ ∀ P : Trajectory, P.Solution K T E →
      Momentum (exterior K P.a) P.I P.h P.v P.F →
      ∀ ψ : ℝ → Scalar, (∀ s ∈ P.I, Potential 6 S (P.v s) (ψ s)) →
        (∀ t, P.annulus t < ⊤) ∧
        LinearResult K T E P ζ ρ ψ (primitive B ζ ρ P.h P.v P.F) (ENNReal.ofReal C) := by
  obtain ⟨ζ, ρ, D, hc, hr, C, hC, hle⟩ := fixed_data B six_three hS
  refine ⟨ζ, ρ, C, hC, ?_⟩
  intro P hp hm ψ hs
  have ha := Smoothing.alpha_lt_top hK hE hw hq hid P hp
  have hf (t : ℝ) := (LinearApply.annulus_le_α hK hp t).trans_lt ha
  exact ⟨hf, solution hK hp hm hc hr B hS hs (fun s hi =>
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((annulus_le P hi le_rfl).trans_lt (hf s))) hle⟩

end Finn.FarSource
