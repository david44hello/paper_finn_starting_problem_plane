-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FreeLiftDerivative
public import Finn.FreeLiftStieltjes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.FreeLift

open Finn.Weak Finn.Tested

/-! The tested free identity (10). The scalar factor h has bounded
variation. All differentiation in the product formula is on the other
factor, the free adjoint pairing. -/

variable {P : Trajectory} {E g : Field}

theorem integrable_deriv (hE : Lift E) (hp : P.Admissible) (hg : test g) (s t : ℝ) :
    IntegrableOn (fun r => dot (P.h r • Dx 0 E - lap E)
      (freeAdjoint P.h t (t-r) g)) (Ioo s t) := by
  have hh := speed hp
  have hs := free_samples hh hg s t volume
  have hb (r : ℝ) : ‖P.h r‖ ≤ 1 := by rw [Real.norm_of_nonneg (hh.2 r).1]; exact (hh.2 r).2
  have hi := (hs.integrable_dot (dx_memLp hE)).bdd_mul
    hh.1.aestronglyMeasurable (ae_of_all _ hb)
  refine (hi.sub (hs.integrable_dot (lap_memLp hE))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [dot_sub_left
    (integrable_inner ((dx_memLp (p := 2) hE).const_smul _) (hs.mem hr))
    (integrable_inner (lap_memLp (p := 2) hE) (hs.mem hr)), dot_smul_left]
  rfl

/-- Equation (10) paired with a smooth solenoidal test. The time product
uses the Stieltjes measure of the admissible speed, without requiring a
density of that measure or any additional heat-flow hypothesis. -/
theorem freeLift (hE : Lift E) : Tested.FreeLift E := by
  intro P hp _ s t hst g hg
  have hh := continuous_speed hp
  have he := stieltjes_product hh hst.le (continuous_pairing hh hE hg s t)
    (fun _ hr => pairing_deriv hE hh hg hr.2) (integrable_deriv hE hp hg s t)
  have hz : freeAdjoint P.h t (t-t) g = g := by ext; simp [freeAdjoint]
  rw [hz] at he
  have hsrc (r : ℝ) : source P E r = (P.lam * P.h r) • (P.h r • Dx 0 E - lap E) := by
    rw [source, smul_sub, smul_smul, mul_assoc, ← sq]
  simp_rw [hsrc, dot_smul_left, mul_assoc, integral_const_mul]
  linear_combination P.lam * he

end Finn.FreeLift
