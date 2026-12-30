-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationInput

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open Vorticity FarSource

/-! Passing from the actual drift to the unit drift. A trajectory with
finite start need not satisfy the shift bound for arbitrarily early times.
The source vanishes on those slices. -/

def ShiftAt (h : Speed) (t τ : ℝ) : Prop :=
  ∀ w, (1/2 : ℝ) * bracket w τ ≤ radius (w - (distance h t τ, 0)) + Real.sqrt τ

def Moving (h : Speed) (t : ℝ) (f : ℝ → Scalar) : Prop :=
  ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ShiftAt h t τ ∨ f (t-τ) =ᵐ[volume] 0

variable {P : Trajectory} {t τ : ℝ} {ζ ρ : Scalar} {ψ : ℝ → Scalar} {B : Flow}
  {S : ℝ≥0∞}

theorem shift_or_zero (ha : P.Admissible) (ht : t ∈ P.I) (hτ : 0 < τ) :
    ShiftAt P.h t τ ∨ P.v (t-τ) = 0 ∧ P.F (t-τ) = 0 := by
  have hl : t - τ < t := sub_lt_self _ hτ
  have hm := Tested.speed ha
  have hs (b : ℝ)
      (h : ∀ x ∈ Ioc (t-τ) t, x ∉ Icc b (b+1) → P.h x = 1) : ShiftAt P.h t τ := by
    have hd := ShiftDrift.deficit_on hm.1 hm.2 h hl
    intro w
    simpa only [sub_sub_cancel, distance] using ShiftDrift.shift_of_deficit hl hd w
  rcases ha.2 with h | ⟨b, hb, hrest⟩
  · exact Or.inl (hs 0 fun x _ _ => h x)
  rcases le_total (t-τ) b with he | he
  · exact Or.inr (hrest _ ⟨Tested.earlier ha ht hl, he⟩)
  left
  apply hs b
  intro x hx hx'
  have h1 : b+1 ≤ x := le_of_not_ge fun h => hx' ⟨he.trans hx.1.le, h⟩
  simpa only [sub_add_cancel] using hb.2.2.2 (x-b) (by linarith)

private theorem zero_of_bound {f : Scalar} (hf : Bound 3 f 0) : f =ᵐ[volume] 0 :=
  (eLpNorm_eq_zero_iff (by norm_num : (3:ℝ≥0∞) ≠ 0)).mp (nonpos_iff_eq_zero.mp hf.le)

/-- No measurability of the primitive in time is required. Only the
exceptional set in the slice bounds is reflected across the terminal time. -/
theorem moving (ha : P.Admissible) (ht : t ∈ P.I)
    (hs : System P.I ζ ρ P.h P.v P.F ψ B 3 6 S) :
    (∀ i, Moving P.h t (b₁' ζ ρ P.h P.v P.F ψ B i)) ∧
    (∀ i j, Moving P.h t (b₂' ζ ρ P.v ψ i j)) ∧
    Moving P.h t (stressSize (cutForce ζ P.F)) := by
  have hz (s : ℝ) (hv : P.v s = 0) : velocityNorm 6 P.v s = 0 := by
    simp [velocityNorm, hv]
  have hf (s : ℝ) (hF : P.F s = 0) : tensorNorm annulus (P.F s) 3 = 0 := by
    simp [tensorNorm, hF, matrixSize]
  refine ⟨fun i => ?_, fun i j => ?_, ?_⟩
  · have hr := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hs.stress
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hr] with τ hτ h
    have hpos := mem_Ioi.mp hτ
    rcases shift_or_zero ha ht hpos with hsh | ⟨hv, hF⟩
    · exact Or.inl hsh
    have hb := (h (Tested.earlier ha ht (sub_lt_self t hpos))).first i
    rw [hz _ hv, hf _ hF, add_zero, mul_zero] at hb
    exact Or.inr (zero_of_bound hb)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hpos := mem_Ioi.mp hτ
    rcases shift_or_zero ha ht hpos with hsh | ⟨hv, _⟩
    · exact Or.inl hsh
    have hb := (hs.velocity _ (Tested.earlier ha ht (sub_lt_self t hpos))).second i j
    rw [hz _ hv, mul_zero] at hb
    exact Or.inr (zero_of_bound hb)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rcases shift_or_zero ha ht (mem_Ioi.mp hτ) with hsh | ⟨_, hF⟩
  · exact Or.inl hsh
  right
  exact ae_of_all _ fun z => by simp [stressSize, cutForce, hF, matrixSize]

def slice (n : ℕ) (τ : ℝ) (y : Plane) (f : Scalar) (Ω : Set Plane) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((bracket (y-z) τ ^ n)⁻¹) * ‖f z‖ₑ ∂dx Ω

/-- It suffices to bound whole-plane, unit-drift spatial convolutions.
The scalar upper bound g need not come from a jointly measurable source. -/
theorem history_le {h : Speed} {f : ℝ → Scalar} (hm : Moving h t f)
    (n : ℕ) (Ω : Set Plane) (y : Plane) {g : ℝ → ℝ≥0∞}
    (hg : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), slice n τ y (f (t-τ)) univ ≤ g τ) :
    history h t n Ω f y ≤ ENNReal.ofReal (2 ^ n) * ∫⁻ τ in Ioi (0:ℝ), g τ := by
  rw [history, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hm, hg, ae_restrict_mem measurableSet_Ioi] with τ hτ hb ht
  rcases hτ with hτ | hτ
  · refine le_trans ?_ (mul_le_mul_right hb _)
    rw [slice, show dx univ = volume from Measure.restrict_univ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono' Measure.restrict_le_self (fun z => ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (ShiftDrift.inv_pow_le_of_shift
      (mem_Ioi.mp ht) (hτ (y-z)) n)) _
  refine le_trans (b := ∫⁻ _z, (0 : ℝ≥0∞) ∂dx Ω) ?_ (by simp)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hτ] with z hz
  simp [hz]

end Finn.Representation
