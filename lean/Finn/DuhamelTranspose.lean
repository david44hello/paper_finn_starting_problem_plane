-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelTerminal
public import Finn.DuhamelExchange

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

/-- Combine the free identity with the two integral equations on
opposite clocks. The other terms agree by Fubini on the open triangle. -/
theorem dual (hp : Real.HolderConjugate q p) (hl : VolterraBridge.LowStokes K T P)
    (hZ : FreePair K T P a hp Z j J) (hL : 0 < L)
    (he : ∀ r, e r = -d (L-r)) (hd : Drift d) (hr : Drift e)
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a)))
    (hU : VolterraSolve.Solution (D.kernel d) Z U)
    (hY : E.Solves e (P a g) Y) :
    pairing (exterior K a) (U L) g =
      ∑ i, J i (E.reconstruct e (P a g) Y j i L) := by
  have h0 : MemLp (0 : Force) (ENNReal.ofReal q) (dx (exterior K a)) := MemLp.zero
  obtain ⟨_,_,hC,_,hA,_⟩ := D.bounds hd h0
  obtain ⟨C,hB,hD⟩ := E.kernel_bound hr true
  have hD' : VolterraSolve.KernelBound (E.kernel e true 0) C :=
    fun t s hs => hD 0 t s hs
  have hx := DuhamelExchange.exchange (bilinear (exterior K a) hp)
    hL hd.1 (fun r => by simpa only [Real.norm_eq_abs] using hd.2 r)
    hC (D.action hd) hA hB (E.action hr true 0) hD' hU hY
    (fun _ _ _ hst _ => transpose_kernel D E hp hl d he hst)
  rw [← pair_eq hp (x := U L) EventuallyEq.rfl hg.coeFn_toLp,
    initial_term D E hp hl hL hU hg, final_term E hp hZ hL he hr hg hY, hx.2.2]

def atVelocity (Ω : Set Plane) (hp : Real.HolderConjugate q p) (f : Field) :
    Fin 2 → X Ω p →L[ℝ] ℝ :=
  fun i => if i = 0 then bilinear Ω hp (pack Ω q f) else 0

theorem velocity_free (hp : Real.HolderConjugate q p)
    (hf : Good (exterior K a) q f) (Z : ℝ → X (exterior K a) q)
    (hZ : ∀ t > 0, ⇑(Z t) =ᵐ[dx (exterior K a)] T.forward a 0 t 0 f)
    (H : VolterraTop.Laws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hq : 2 ≤ q) :
    FreePair K T P a hp Z false (atVelocity (exterior K a) hp f) := by
  intro t ht g hg
  have hq'' : p ≤ 2 := by simpa only [hp.conjExponent_eq] using conj_le_two hq
  have hpg : Good (exterior K a) p (P a g) := by
    obtain ⟨_,_,hP⟩ := H.helmholtz p hp.symm.lt
    exact ⟨(hP _ ha g hg).1,(hP _ ha g hg).2.1⟩
  have hfm := hf.1
  have hi := (Lp.memLp _).ae_eq (hZ t ht)
  let := hp.ennrealOfReal
  have hpair := memLp_one_iff_integrable.mp ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 hi hg)
  have h0 : MeasurableSpeed 0 := ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have hw := (H.duality a ha 0 h0 0 t ht q hq q le_rfl g
    (by rwa [hp.conjExponent_eq])).1 false f hf hpair
  simp only [Fin.sum_univ_two,atVelocity,one_ne_zero,↓reduceIte]
  rw [pair_eq hp (hZ t ht) hg.coeFn_toLp, pair_eq hp
    (show ⇑(pack (exterior K a) q f) =ᵐ[dx (exterior K a)] f by
      rw [pack_eq hfm]; exact hfm.coeFn_toLp)
    (free_ae H.stokes hp.symm.lt hq'' ha hpg ht false 0)]
  simpa [flow, VolterraTop.frozen, component] using hw

end Finn.DuhamelPair
