-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraSpatial
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraBridge

open Window VolterraSpace
variable {Ω K : Set Plane} {T : Evolution} {P : Projection}
  {v w f g : Field} {q a t k : ℝ} {h d : Speed} {b : Bool}

/-- For each admissible datum at a positive lag, the velocity has a C¹
representative in the open fluid region. This condition is local in space.
It prescribes no rate or derivative bound. -/
def Interior (K : Set Plane) (T : Evolution) : Prop :=
  ∀ b a, a ∈ Ioc (0 : ℝ) (1/4) → ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s < t →
    ∀ q : ℝ, 1 < q → q ≤ 2 → ∀ f, Good (exterior K a) q f →
      ContDiffOn ℝ 1 (flow T b a h t s f) (exterior K a)

theorem Interior.free (hi : Interior K T) (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < t)
    (hq : 1 < q) (hq' : q ≤ 2) (hf : Good (exterior K a) q f) :
    ContDiffOn ℝ 1 (T.forward a 0 t 0 f) (exterior K a) :=
  hi false a ha 0 ⟨measurable_const, fun _ => ⟨le_rfl,zero_le_one⟩⟩ 0 t ht q hq hq' f hf

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)
  {Y : ℝ → X (exterior K a) q}

private theorem smooth_pair (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (ht : 0 < t) (j : Bool) (i : Fin 2)
    (hg : SmoothTest (exterior K a) g) :
    pairing (exterior K a) (D.reconstruct d f Y j i t) g =
      pairing (exterior K a) (component j i (T.forward a 0 t 0 f)) g +
        ∫ r in Ioo 0 t, d r * pairing (exterior K a)
          (component j i (T.forward a 0 (t-r) 0 (P a (Y r)))) g := by
  have hp : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) :=
    (hg.1.continuous.memLp_of_hasCompactSupport hg.2.1).restrict _
  let := (Real.HolderConjugate.conjExponent D.lower).ennrealOfReal
  exact (D.tested_q hd hf hY j i ht g hp (Finn.Tested.integrable_inner
    (Lp.memLp _) hp)).2

/-- Spatial differentiation in the distributional sense commutes with the
Volterra reconstruction. Integration by parts is applied only to the fixed
Stokes orbits at positive lags. -/
theorem weak_derivative (hK : Body K) (hi : Interior K T) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hY : D.Solves d f Y) (ht : 0 < t) (i : Fin 2)
    (hg : SmoothTest (exterior K a) g) :
    pairing (exterior K a) (D.reconstruct d f Y true i t) g =
      -pairing (exterior K a) (D.reconstruct d f Y false 0 t) (Dx i g) := by
  rw [smooth_pair D hd hf hY ht true i hg,
      smooth_pair D hd hf hY ht false 0 (EnergyTest.smooth_dx hg i)]
  have ho := open_domain hK a
  simp only [component, Bool.false_eq_true, ↓reduceIte]
  rw [parts ho (hi.free D.scale ht D.lower D.upper hf) hg, neg_add, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hp := projection_good D.helmholtz D.lower D.scale (Y r)
  rw [parts ho (hi.free D.scale (sub_pos.mpr hr.2) D.lower D.upper hp) hg, mul_neg]

/-- Only the undifferentiated velocity class has to be specified. Its two
derivatives are then determined by testing. -/
theorem derivative (hK : Body K) (hi : Interior K T) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hY : D.Solves d f Y) (ht : 0 < t)
    (hv : ContDiffOn ℝ 1 v (exterior K a))
    (he : v =ᵐ[dx (exterior K a)] D.reconstruct d f Y false 0 t)
    (i : Fin 2) :
    Dx i v =ᵐ[dx (exterior K a)] D.reconstruct d f Y true i t := by
  have : IsFiniteMeasureOnCompacts (dx (exterior K a)) := by unfold dx; infer_instance
  refine identify (open_domain hK a) hv ((Lp.memLp _).locallyIntegrable
    (Fact.out : 1 ≤ ENNReal.ofReal q)) i fun g hg => ?_
  rw [congr_left he, weak_derivative D hK hi hd hf hY ht i hg]

end Finn.VolterraBridge
