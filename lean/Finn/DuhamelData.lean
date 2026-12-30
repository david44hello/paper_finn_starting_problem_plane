-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelTranspose
public import Finn.DuhamelStress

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

theorem velocity_value (hp : Real.HolderConjugate q p)
    (hf : MemLp f (ENNReal.ofReal q) (dx Ω)) {y : Fin 2 → X Ω p}
    (hy : ⇑(y 0) =ᵐ[dx Ω] v) :
    (∑ i, atVelocity Ω hp f i (y i)) = pairing Ω f v := by
  have hx : ⇑(pack Ω q f) =ᵐ[dx Ω] f := by
    rw [pack_eq hf]
    exact hf.coeFn_toLp
  simpa [Fin.sum_univ_two,atVelocity] using
    (pair_eq hp hx hy : bilinear Ω hp (pack Ω q f) (y 0) = pairing Ω f v)

def atStress (Ω : Set Plane) (hp : Real.HolderConjugate q p) (F : Force) :
    Fin 2 → X Ω p →L[ℝ] ℝ :=
  fun i => -bilinear Ω hp (pack Ω q (fun x => F x i))

theorem stress_value (hp : Real.HolderConjugate q p)
    (hf : MemLp F (ENNReal.ofReal q) (dx Ω)) {y : Fin 2 → X Ω p}
    (hy : ∀ i, ⇑(y i) =ᵐ[dx Ω] Dx i v) :
    (∑ i, atStress Ω hp F i (y i)) = -(∫ x, pair (F x) (grad v x) ∂dx Ω) := by
  let := hp.ennrealOfReal
  have hi (i : Fin 2) : Integrable (fun x => inner ℝ (F x i) (grad v x i)) (dx Ω) :=
    Finn.Tested.integrable_inner (hf.eval i) ((Lp.memLp _).ae_eq (hy i))
  simp only [pair]
  rw [integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : ⇑(pack Ω q (fun x => F x i)) =ᵐ[dx Ω] (fun x => F x i) := by
    rw [pack_eq (hf.eval i)]
    exact (hf.eval i).coeFn_toLp
  exact congrArg Neg.neg (pair_eq hp hx (hy i))

include D in
theorem stress_free (hp : Real.HolderConjugate q p)
    (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    FreePair K T P a hp (DuhamelColumn.freeStress K T a q F) true
      (atStress (exterior K a) hp F) := by
  intro t ht g hg
  let := hp.ennrealOfReal
  have h0 : MeasurableSpeed 0 := ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have hc := (D.laws.duality a D.scale 0 h0 0 t ht q D.high q le_rfl g
    (by rwa [hp.conjExponent_eq])).2 F hf (Finn.Tested.integrable_inner (D.stress_mem ht hf) hg)
  obtain ⟨_,_,hP⟩ := D.laws.helmholtz p hp.symm.lt
  obtain ⟨hm,hs,_⟩ := hP a D.scale g hg
  have hp' : p ≤ 2 := by simpa only [hp.conjExponent_eq] using conj_le_two D.high
  rw [pair_eq hp (D.free_ae ht hf) hg.coeFn_toLp]
  refine hc.trans (stress_value hp hf (v := T.forward a 0 t 0 (P a g)) ?_).symm
  exact fun i => free_ae D.laws.stokes hp.symm.lt hp' D.scale ⟨hm,hs⟩ ht true i

end Finn.DuhamelPair
