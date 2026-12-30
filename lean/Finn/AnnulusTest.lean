-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusInterior

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Annulus

open scoped ContDiff
open FreeLift

/-! Spatial translation of tests and the derivative of a solenoidal
test in the first direction. -/

variable {g : Field} {Ω : Set Plane} {d : ℝ}

def shift (g : Field) (d : ℝ) : Field := fun x => g (x + (d,0))

theorem shift_Dx (i : Fin 2) (g : Field) (d : ℝ) :
    Dx i (shift g d) = shift (Dx i g) d := by
  funext x
  unfold shift Dx
  rw [fderiv_comp_add_right]

theorem shift_lap (g : Field) (d : ℝ) : lap (shift g d) = shift (lap g) d := by
  funext x
  simp only [lap, shift_Dx]
  rfl

theorem shift_div (hg : ∀ x, divV g x = 0) (d : ℝ) (x : Plane) :
    divV (shift g d) x = 0 := by
  simpa only [divV, shift_Dx, shift] using hg (x + (d,0))

theorem shift_smooth (hg : SmoothTest Ω g) (d : ℝ) :
    SmoothTest ((fun x : Plane => x + (d,0)) ⁻¹' Ω) (shift g d) := by
  have hc : Continuous (fun x : Plane => x + (d,0)) := by fun_prop
  have hs : tsupport (shift g d) ⊆ (fun x : Plane => x + (d,0)) ⁻¹' tsupport g :=
    closure_minimal (fun _ h => subset_tsupport g h) ((isClosed_tsupport g).preimage hc)
  exact ⟨hg.1.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Plane => x + (d,0))),
    ((Homeomorph.addRight (d,0)).isCompact_preimage.mpr hg.2.1).of_isClosed_subset
      (isClosed_tsupport _) hs, hs.trans (preimage_mono hg.2.2)⟩

theorem shift_mem (hg : SmoothTest Ω g) (d : ℝ) :
    MemLp (shift g d) (4/3) volume :=
  (shift_smooth hg d).1.continuous.memLp_of_hasCompactSupport (shift_smooth hg d).2.1

theorem shift_pairing (U : Flow) (g : Field) (h : Speed) (t r : ℝ) :
    pairing univ (moving U h t r) g = pairing univ (U r) (shift g (displacement h t r)) := by
  simp only [pairing, dx, Measure.restrict_univ]
  rw [← integral_add_right_eq_self (fun x => inner ℝ (moving U h t r x) (g x))
    (displacement h t r,0)]
  simp only [moving, add_sub_cancel_right, shift]

private theorem Dx2 (hg : ContDiff ℝ ∞ g) (i j : Fin 2) (x : Plane) :
    Dx i (Dx j g) x = fderiv ℝ (fderiv ℝ g) x (axis i) (axis j) := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  unfold Dx
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

theorem div_Dx (hg : SmoothTest Ω g) (hd : ∀ x, divV g x = 0) (x : Plane) :
    divV (Dx 0 g) x = 0 := by
  let A (i : Fin 2) (y : Plane) := Dx i g y i
  have ha (i : Fin 2) : HasFDerivAt (A i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (Dx i g) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (((Tested.smooth_Dx hg i).1.differentiable (by simp)) x).hasFDerivAt
  have he : (∑ i, A i) = 0 := by
    ext y
    simpa only [Finset.sum_apply, Pi.zero_apply, A, divV] using hd y
  have h := (HasFDerivAt.sum (u := Finset.univ) (fun i _ => ha i)).fderiv
  rw [he, fderiv_zero, Pi.zero_apply] at h
  have hz := congrArg (fun f : Plane →L[ℝ] ℝ => f (axis 0)) h.symm
  rw [Fin.sum_univ_two] at hz
  change Dx 0 (Dx 0 g) x 0 + Dx 0 (Dx 1 g) x 1 = 0 at hz
  rw [divV, Fin.sum_univ_two, Dx2 hg.1 1 0,
    (hg.1.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (axis 1) (axis 0),
    ← Dx2 hg.1]
  exact hz

end Finn.Annulus
