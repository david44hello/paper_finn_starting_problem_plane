-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraLowCompare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraBridge

open Window VolterraSpace VolterraSolenoidal VolterraCompare
variable {K : Set Plane} {T : Evolution} {P : Projection}
    {q r a t : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
    (D : Inputs K T P a q) {d : Speed} {f : Field}

/-! The velocity and first derivative have parallel Neumann expansions.
The iterates themselves satisfy the weak derivative relation across the
boundary. Here the only spatial assumption concerns the fixed Stokes
semigroup at positive time. -/

def step (d : Speed) (f : Field) : ℕ → ℝ → X (exterior K a) q
  | 0 => free K T a q false 0 f
  | n+1 => fun t => ∫ u in Ioo 0 t, D.kernel d false 0 t u (neumann D d f n u)

theorem step_derivative (hp : StokesParts K T a q 0) (hd : Drift d)
    (hf : Good (exterior K a) q f) (n : ℕ) (ht : 0 < t)
    {g : Field} (hg : SmoothTest univ g) :
    pairing (exterior K a) (neumann D d f n t) g =
      -pairing (exterior K a) (step D d f n t) (Dx 0 g) := by
  cases n with
  | zero =>
    rw [step, neumann, VolterraSolve.term,
      congr_left (free_ae D.stokes D.lower D.upper D.scale hf ht true 0),
      congr_left (free_ae D.stokes D.lower D.upper D.scale hf ht false 0)]
    exact hp t ht f hf g hg
  | succ n =>
    exact integral_derivative D 0 hp (neumann_integrable D hd hf n false 0 ht)
      (neumann_integrable D hd hf n true 0 ht) hg

/-- Both the time convolution and the sum converge absolutely. -/
theorem step_sum (hd : Drift d) (hf : Good (exterior K a) q f) (ht : 0 < t) :
    HasSum (fun n => step D d f n t) (D.reconstruct d f (D.solution d f) false 0 t) := by
  have ha := neumann_absolute D hd hf false 0 ht
  have hsum : Summable (fun n => step D d f n t) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_norm
    apply tsum_eNorm_ne_top_iff_summable_norm.mp
    refine (lt_of_le_of_lt ?_ ha).ne
    exact tsum_le_tsum fun n => eNorm_integral_le_lintegral_eNorm _
  convert hsum.hasSum using 1
  rw [hsum.tsum_eq_zero_add]
  simp only [step, Inputs.reconstruct]
  congr 1
  rw [← integral_tsum (f := fun n u => D.kernel d false 0 t u (neumann D d f n u))
    (fun n => (neumann_integrable D hd hf n false 0 ht).1) ha.ne]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  exact (D.kernel d false 0 t u).map_tsum
    (((D.solution_spec hd hf).2 u hu.1).summable)

end Finn.VolterraBridge
