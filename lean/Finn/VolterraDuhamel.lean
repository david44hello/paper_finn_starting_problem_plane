-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraLow
public import Finn.VolterraTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraBridge

open Window VolterraSpace
variable {Ω K : Set Plane} {T : Evolution} {P : Projection}
  {v w f g : Field} {q a t k : ℝ} {h d : Speed} {b : Bool}

/-- Change spatial representatives separately at every integration time.
The statement only uses scalar time integrations. -/
theorem change_rep {p : ℝ≥0∞} {v' : Field} {U V : Flow}
    (he : v' =ᵐ[dx Ω] v) (hV : ∀ u ∈ Ioo 0 t, U u =ᵐ[dx Ω] V u)
    (ht : Window.Tested Ω p t v w d U) : Window.Tested Ω p t v' w d V := by
  intro g hg hi
  have hI : Integrable (fun y => inner ℝ (v y) (g y)) (dx Ω) :=
    hi.congr (he.mono fun y hy => by dsimp; rw [hy])
  have he' : (fun u => d u * pairing Ω (U u) g) =ᵐ[volume.restrict (Ioo 0 t)]
      fun u => d u * pairing Ω (V u) g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [congr_left (hV u hu)]
  obtain ⟨h₁,h₂⟩ := ht g hg hI
  exact ⟨h₁.integrable.congr he', by rw [congr_left he, h₂, integral_congr_ae he']⟩

/-- The lower branch of the tested formula, including the full range
of output exponents, follows from the series for the velocity alone. -/
theorem tested_low (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (b : Bool) (s : ℝ)
    (ht : 0 < t) (hq : 1 < q) (hf : Good (exterior K a) q f)
    {r : ℝ} (hqr : q ≤ r) (hr' : r ≤ 2) (j : Bool) (i : Fin 2) :
    let V := fun u => flow T b a h (s+u) s f
    Window.Tested (exterior K a) (ENNReal.ofReal (Real.conjExponent r)) t
      (component j i (V t)) (component j i (T.forward a 0 t 0 f))
      (fun u => signedSpeed b h (s+u))
      (fun u => component j i (T.forward a 0 t u (P a (Dx 0 (V u))))) := by
  let := exponent_fact hq
  have D := L.inputs hs hp ha hq (hqr.trans hr')
  have hd := signed_drift hh b s
  have hY := (D.solution_spec hd hf).1
  refine change_rep (component_eq hK hi hr D hh b s ht hf j i) ?_
    (D.tested_r hd hf hY hqr hr' j i ht)
  intro u hu
  exact L.lag a ha q hq (hqr.trans hr') u t hu.2 _ _ (Lp.memLp _)
    (first_eq hK hi hr D hh b s hu.1 hf) j i

end Finn.VolterraBridge
