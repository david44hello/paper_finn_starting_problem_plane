-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelPair

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelPair

open Window VolterraSpace
variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q p t s L : ℝ} {d e h : Speed} {u v f g : Field} {F : Force}
  [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : DuhamelColumn.Inputs K T P a q) (E : Inputs K T P a p)
  {Z U : ℝ → X (exterior K a) q} {Y : ℝ → X (exterior K a) p}
  {j : Bool} {J : Fin 2 → X (exterior K a) p →L[ℝ] ℝ}

/-- Pairing a free forward orbit against any test amounts to applying
the two specified test functionals to the free backward orbit. -/
def FreePair (K : Set Plane) (T : Evolution) (P : Projection) (a : ℝ)
    (hp : Real.HolderConjugate q p) (Z : ℝ → X (exterior K a) q)
    (j : Bool) (J : Fin 2 → X (exterior K a) p →L[ℝ] ℝ) : Prop :=
  ∀ t > 0, ∀ g : Field, ∀ hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a)),
    bilinear (exterior K a) hp (Z t) (hg.toLp g) =
      ∑ i, J i (free K T a p j i (P a g) t)

include E in
theorem initial_term (hp : Real.HolderConjugate q p) (hl : VolterraBridge.LowStokes K T P)
    (hL : 0 < L) (hU : VolterraSolve.Solution (D.kernel d) Z U)
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a))) :
    let B := bilinear (exterior K a) hp
    B (U L) (hg.toLp g) = B (Z L) (hg.toLp g) -
      ∫ u in Ioo 0 L, d u * B (U u) (free K T a p true 0 (P a g) (L-u)) := by
  intro B
  let A := B.flip (hg.toLp g)
  change A (U L) = A (Z L) - _
  rw [hU.eqn L hL,map_add,← A.integral_comp_comm (hU.integrable L hL),
    sub_eq_add_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have ht := sub_pos.mpr hu.2
  have he : E.op true 0 (L-u) (hg.toLp g) = free K T a p true 0 (P a g) (L-u) := by
    have hx := hl.lag a D.scale p E.lower E.upper 0 (L-u) ht _ _ (Lp.memLp _) hg.coeFn_toLp true 0
    rw [sub_zero] at hx
    have hpg : Good (exterior K a) p (P a g) := by
      obtain ⟨_,_,hP⟩ := E.helmholtz p E.lower
      exact ⟨(hP _ E.scale g hg).1,(hP _ E.scale g hg).2.1⟩
    exact Lp.ext ((E.op_ae ht true 0 _).trans (hx.trans
      (free_ae E.stokes E.lower E.upper E.scale hpg ht true 0).symm))
  rw [D.kernel_apply,map_smul,smul_eq_mul]
  change d u * bilinear _ hp (D.op L u (U u)) (hg.toLp g) = _
  rw [transpose D E hp hl hu.2, he, mul_neg]

theorem final_term (hp : Real.HolderConjugate q p) (hZ : FreePair K T P a hp Z j J)
    (hL : 0 < L) (he : ∀ r, e r = -d (L-r)) (hd : Drift e)
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a)))
    (hY : E.Solves e (P a g) Y) :
    let B := bilinear (exterior K a) hp
    (∑ i, J i (E.reconstruct e (P a g) Y j i L)) =
      B (Z L) (hg.toLp g) - ∫ r in Ioo 0 L, d r * B (Z r) (Y (L-r)) := by
  intro B
  have hpg : Good (exterior K a) p (P a g) := by
    obtain ⟨_,_,hP⟩ := E.helmholtz p E.lower
    exact ⟨(hP _ E.scale g hg).1,(hP _ E.scale g hg).2.1⟩
  have hb := fun i => E.tested hd hpg hY j i hL (J i)
  let I := fun r => d r * B (Z r) (Y (L-r))
  have href : (∫ r in Ioo 0 L, I (L-r)) = ∫ r in Ioo 0 L, I r := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_comp_sub_left I, sub_self, sub_zero,
      intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [fun i => (hb i).2]
  rw [Finset.sum_add_distrib, ← hZ L hL g hg, ← integral_finsetSum _
    (fun i _ => (hb i).1.integrable), sub_eq_add_neg, ← href, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hx := hZ (L-r) (sub_pos.mpr hr.2) (Y r) (Lp.memLp _)
  rw [Lp.toLp_coeFn] at hx
  simp only [I, B, sub_sub_cancel, hx, he, Finset.mul_sum, Finset.sum_neg_distrib, neg_mul, Inputs.op_apply]

end Finn.DuhamelPair
