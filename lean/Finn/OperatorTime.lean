-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.OperatorScaling
public import Finn.VolterraTop
public import Finn.Translate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Operator

open Window
variable {K Ω : Set Plane} {T : Evolution} {P : Projection} {a t s : ℝ}
  {u v g f : Field} {h : Speed} {F : Force}

/-- The choice of initial time drops out of the series at constant speed.
Time translation of differentiated orbits follows for the same reason. -/
private theorem unit : MeasurableSpeed unitDrive :=
  ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem low_time (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : VolterraBridge.LowStokes K T P) (hi : VolterraBridge.Interior K T)
    (hr : VolterraBridge.LowRep K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hst : s < t) (d : ℝ) (hu : Datum (exterior K a) u) (b j : Bool) (i : Fin 2) :
    component j i (flow T b a unitDrive (t+d) (s+d) u) =ᵐ[dx (exterior K a)]
      component j i (flow T b a unitDrive t s u) := by
  let := VolterraSpace.exponent_fact (by norm_num : (1:ℝ) < 2)
  have D := L.inputs hs hp ha (by norm_num : (1:ℝ) < 2) le_rfl
  have hgood : VolterraSpace.Good (exterior K a) 2 u := by
    simpa only [VolterraSpace.Good,Datum,ENNReal.ofReal_ofNat] using hu
  have ht := sub_pos.mpr hst
  have h₁ := VolterraBridge.component_eq hK hi hr D unit b (s+d) ht hgood j i
  have h₂ := VolterraBridge.component_eq hK hi hr D unit b s ht hgood j i
  rw [show s+d+(t-s) = t+d by ring] at h₁
  rw [add_sub_cancel] at h₂
  exact h₁.trans h₂.symm

theorem high_time (hs : Stokes K T) (hp : Helmholtz K P)
    (H : VolterraTop.HighStokes K T P) (hr : VolterraTop.HighRep K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hst : s < t) (d : ℝ)
    (hu : MemLp u 4 (dx (exterior K a))) (hsol : Solenoidal (exterior K a) u) :
    T.forward a unitDrive (t+d) (s+d) u =ᵐ[dx (exterior K a)]
      T.forward a unitDrive t s u := by
  let := VolterraSpace.exponent_fact (by norm_num : (1:ℝ) < 4)
  have D := H.inputs hs hp ha (by norm_num : (2:ℝ) < 4)
  have hgood : VolterraTop.Good (exterior K a) 4 u :=
    ⟨by simpa using hu,hsol⟩
  have ht := sub_pos.mpr hst
  have h₁ := hr a 4 D false unitDrive unit (s+d) (t-s) ht u hgood
  have h₂ := hr a 4 D false unitDrive unit s (t-s) ht u hgood
  rw [show s+d+(t-s) = t+d by ring] at h₁
  rw [add_sub_cancel] at h₂
  exact h₁.trans h₂.symm

/-- For stresses the time law follows by testing against the gradient
of the translated adjoint. No time shift hypothesis on T is used. -/
theorem autonomous (hK : Body K) (hw : Window K T) (hs : Stokes K T)
    (hp : Helmholtz K P) (hd : Duality K T P) (hl : Finn.Tested.ProjectionLaws K T P)
    (L : VolterraBridge.LowStokes K T P) (hi : VolterraBridge.Interior K T)
    (hL : VolterraBridge.LowRep K T P) (H : VolterraTop.HighStokes K T P)
    (hH : VolterraTop.HighRep K T P) (ha : a ∈ Ioc (0:ℝ) (1/4)) :
    Translate.Autonomous K T a := by
  obtain ⟨_,_,hP⟩ := hp 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hP
  have proj {f : Field} (hf : MemLp f 2 (dx (exterior K a))) : Datum (exterior K a) (P a f) :=
    ⟨(hP a ha f hf).1,(hP a ha f hf).2.1⟩
  constructor
  · exact fun _ _ d hst _ hu hsol => high_time hs hp H hH ha hst d hu hsol
  · intro t s d hst u hu
    refine ((hl a ha unitDrive unit _ _ (show s+d < t+d by linarith)).2 u hu).trans ?_
    refine EventuallyEq.trans ?_ ((hl a ha unitDrive unit _ _ hst).2 u hu).symm
    exact low_time hK hs hp L hi hL ha hst d (proj hu) false false 0
  · intro t s d hst F hf
    have : IsFiniteMeasureOnCompacts (dx (exterior K a)) := by unfold dx; infer_instance
    have ht' : s+d < t+d := by linarith
    refine Holder.ae_of_tests (VolterraBridge.open_domain hK a)
      ((Finn.Tested.divergence_mem hw ha unit ht' hf).locallyIntegrable one_le_two)
      ((Finn.Tested.divergence_mem hw ha unit hst hf).locallyIntegrable one_le_two) ?_
    intro g hg
    have hm := DualMild.smooth_mem hg
    rw [stress_pair hw hd ha unit ht' hf hm, stress_pair hw hd ha unit hst hf hm]
    have he (i : Fin 2) : Dx i (T.adjoint a unitDrive (t+d) (s+d) (P a g))
        =ᵐ[dx (exterior K a)] Dx i (T.adjoint a unitDrive t s (P a g)) := by
      simpa only [component,flow,ite_true,neg_add,neg_neg] using
        low_time hK hs hp L hi hL ha (neg_lt_neg hst) (-d) (proj hm) true true i
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr he] with y hy
    exact congrArg (pair (F y)) (funext hy)

end Finn.Operator
