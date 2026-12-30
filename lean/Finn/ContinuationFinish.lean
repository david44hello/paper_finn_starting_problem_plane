-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ContinuationLocal
public import Finn.ContinuationBound
public import Finn.ContinuationControl
public import Finn.ContinuationResponse

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation

open InitialPerturb

variable {Ω K : Set Plane} {f : Field} {h : Speed} {v x y : Flow}
    {T : Evolution} {P : Window.Projection}

/-- The scalar contraction chooses only a space-time class. Use the
linear response as the time representative. The test integrals are
unchanged because their integrands vanish outside positive times. -/
theorem momentum (he : ∀ t > 0, EqTo Ω t x y)
    (hm : Momentum Ω (Ioi 0) h y (nonlinearStress v x)) :
    Momentum Ω (Ioi 0) h y (nonlinearStress v y) := by
  have ha : ∀ᵐ p ∂Global.ambient Ω, 0 < p.1 → x p.1 p.2 = y p.1 p.2 := by
    filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
      Global.eqTo_iff.mp (he (n+1) (by positivity)))] with p hp ht
    obtain ⟨n,hn⟩ := exists_nat_gt p.1
    exact hp n ⟨⟨ht,hn.trans (lt_add_one _)⟩,mem_univ _⟩
  intro φ hφ
  have heq : ∀ᵐ p ∂Global.ambient Ω,
      pair (nonlinearStress v x p.1 p.2) (grad (φ p.1) p.2) =
      pair (nonlinearStress v y p.1 p.2) (grad (φ p.1) p.2) := by
    filter_upwards [ha] with p hp
    by_cases ht : 0 < p.1
    · simp only [pair,nonlinearStress,Pi.sub_apply,Pi.neg_apply,tensor,hp ht]
    · have hz : φ p.1 = 0 := by
        ext z
        have hzero : φ p.1 z = 0 :=
          image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ)
            (x := (p.1,z)) (fun h => ht (hφ.2.2.1 h).1)
        rw [hzero]; rfl
      simp [hz,pair,grad,Dx]
  obtain ⟨hi,hval⟩ := hm φ hφ
  refine ⟨hi.congr ?_,Eq.trans (integral_congr_ae ?_) hval⟩
  · filter_upwards [heq] with p hp
    simp only [hp]
  · filter_upwards [heq] with p hp
    simp only [hp]

theorem existence (A : VolterraJoint.Operators K T P) (test : EnergyTest.Testing K)
    (hs : LiftMild.Solver K) (hm : ReverseFlow.StokesMild K T)
    (hd : ∀ a ∈ Ioc (0:ℝ) (1/4), DualMild.Density (exterior K a)) :
    InitialPerturb.Existence K := by
  intro a ha E hE h hh v hv f hf
  obtain ⟨R,hR⟩ := exists_response A test hs hm ha (hd a ha) hE hh hv hf
  have hc := control A.body ha hE hh hv hf test hR
  have hb := bounded A.body ha hE hh hv hf test hR
  have hloc := loc_of_background hE hh hv
  have hres (x : Flow) (hx : Loc (exterior K a) x) : Loc (exterior K a) (R x) :=
    fun t ht => EnergyUnique.energy_memLp_four (Tested.measurable_exterior A.body a)
      (hR.energy x hx t ht)
  obtain ⟨x,hx,he⟩ := global_fixed hc hloc hres hb (Local.unique hloc hc) (Local.extend hloc hc hres)
  exact ⟨R x,hR.weak x hx,hR.initial x hx,hR.sol x hx,hR.energy x hx,
    momentum he (hR.momentum x hx)⟩

end Finn.Continuation
