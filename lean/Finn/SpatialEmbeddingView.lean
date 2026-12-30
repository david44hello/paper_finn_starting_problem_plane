-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SpatialEmbeddingLimit
public import Finn.SpatialEmbeddingBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialEmbedding

open Holder
variable {Ω : Set Plane} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : Input Ω Y} {x : Plane}


/-- The continuous point evaluations, their spatial estimate and the
agreement with the L⁸ inclusion are simultaneous consequences of the
two positive-time estimates and the quarter-power increment. -/
theorem embedding (ho : IsOpen Ω) (A : Input Ω Y) :
    ∃ V : View Ω Y, ∀ w, V.field w =ᵐ[dx Ω] A.embed w := by
  have h := increments A
  choose ev he using evaluated h
  have heq (w : Y) : (fun x => ev x w) =ᵐ[dx Ω] A.embed w := by
    refine EventuallyEq.trans ?_ (represents ho h w)
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact he x (subset_closure hx) w
  obtain ⟨B,hB,hb⟩ := spatial h
  refine ⟨⟨ev,B,hB,?_,?_,?_⟩,heq⟩
  · intro w x hx
    rw [he x hx]
    exact (hb w).1 x hx
  · intro w x hx y hy
    rw [he x hx,he y hy]
    exact (hb w).2 x hx y hy
  · intro v w h₁
    exact A.inj (Lp.ext ((heq v).symm.trans (h₁.trans (heq w))))

/-- Estimates at the level of the L⁸ embedding of the fractional spaces.
The pointwise embedding of the weaker space will be derived. -/
structure Domains (Ω : Set Plane) (T : Evolution) (a : ℝ)
    (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  weak : Input Ω Y
  j : X →L[ℝ] Y
  inj : Function.Injective j
  S : ℝ → Field → X
  C : ℝ
  nonneg : 0 ≤ C
  forward : ∀ s t, t-s ∈ Ioc 0 1 → ∀ f, MemLp f 8 (dx Ω) → Solenoidal Ω f →
    T.forward a 0 t s f =ᵐ[dx Ω] weak.embed (j (S (t-s) f))
  smoothing : ∀ τ ∈ Ioc (0:ℝ) 1, ∀ f, MemLp f 8 (dx Ω) → Solenoidal Ω f →
    ‖S τ f‖ ≤ C * τ ^ (-3/8:ℝ) * (eLpNorm f 8 (dx Ω)).toReal
  increment : ∀ τ ∈ Ioc (0:ℝ) 1, ∀ w : X, ∀ f,
    f =ᵐ[dx Ω] weak.embed (j w) →
    ‖j (S τ f) - j w‖ ≤ C * τ ^ (1/8:ℝ) * ‖w‖

def Estimates (Ω : Set Plane) (T : Evolution) (a : ℝ) : Prop :=
  ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (_ : CompleteSpace X) (_ : SecondCountableTopology X), Nonempty (Domains Ω T a X Y)

theorem powers {T : Evolution} {a : ℝ} (ho : IsOpen Ω) (h : Estimates Ω T a) :
    StokesPowers Ω T a := by
  obtain ⟨X,Y,gx,sx,gy,sy,cx,tx,⟨A⟩⟩ := h
  obtain ⟨V,hV⟩ := embedding ho A.weak
  refine ⟨X,Y,gx,sx,gy,sy,cx,tx,⟨⟨V,A.j,A.inj,A.S,A.C,A.nonneg,?_,A.smoothing,?_⟩⟩⟩
  · exact fun s t ht f hf hs => (A.forward s t ht f hf hs).trans (hV _).symm
  · exact fun τ ht w f hf => A.increment τ ht w f (hf.trans (hV _))

end Finn.SpatialEmbedding
