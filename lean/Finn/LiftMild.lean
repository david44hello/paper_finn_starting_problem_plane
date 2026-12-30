-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

/-! Section 5, existence and representation from rest. The BV integral,
its energy and momentum, and the lift cancellation are proved here and
in the imported LiftMild files. The zero-trace variational solver and
standard laws of the chosen evolution are explicit parameters. -/

variable {K Ω : Set Plane} {T : Evolution} {E e g : Field} {h : Speed}
  {a l s t : ℝ} {z b v : Flow} {F : Stress} {μ : Measure ℝ}

/-- The only extra operator values needed to extend the identity
through the quiescent past are the images of zero. -/
def ZeroMaps (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t : ℝ, s ≤ 0 → s < t →
    let Ω := exterior K a
    T.forward a h t s 0 =ᵐ[dx Ω] 0 ∧ T.divergence a h t s 0 =ᵐ[dx Ω] 0 ∧
      T.projected a h t s 0 =ᵐ[dx Ω] 0

private theorem extend (h0 : ZeroMaps K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hμ : ∀ᵐ r ∂μ, 0 < r)
    (hz : ∀ r ≤ 0, z r = 0) (hb : ∀ r ≤ 0, b r = 0) (hF : ∀ r ≤ 0, F r = 0)
    (hs : s < 0) (hst : s < t)
    (hw : 0 < t → Formula (exterior K a) T a h μ z b F e 0 t g) :
    Formula (exterior K a) T a h μ z b F e s t g := by
  let Ω := exterior K a
  let f := fun r => pairing Ω (T.divergence a h t r (F r) + T.projected a h t r (b r)) g
  let q := fun r => pairing Ω (T.projected a h t r e) g
  have hforward (r : ℝ) (hr : r ≤ 0) (hrt : r < t) :
      pairing Ω (T.forward a h t r (z r)) g = 0 := by
    rw [hz r hr, pairing_eq_of_ae (h0 a ha h hh r t hr hrt).1]
    simp [pairing]
  have hi : IntegrableOn f (Ioo 0 t) ∧ IntegrableOn q (Ioo 0 t) μ ∧
      pairing Ω (z t) g = (∫ r in Ioo 0 t, f r) + ∫ r in Ioo 0 t, q r ∂μ := by
    rcases lt_or_ge 0 t with ht|ht
    · obtain ⟨hi,hj,he⟩ := hw ht
      refine ⟨hi,hj,?_⟩
      rw [hforward 0 le_rfl ht,zero_add] at he
      exact he
    · simp [Ioo_eq_empty_of_le ht,hz _ ht,pairing]
  have hf : (Ioo s t).indicator f = (Ioo 0 t).indicator f := by
    funext r
    by_cases hr : r ∈ Ioo s t
    · rw [indicator_of_mem hr]
      by_cases hr' : 0 < r
      · rw [indicator_of_mem (show r ∈ Ioo 0 t from ⟨hr',hr.2⟩)]
      have hr₀ := le_of_not_gt hr'
      obtain ⟨_,hd,hp⟩ := h0 a ha h hh r t hr₀ hr.2
      rw [indicator_of_notMem (show r ∉ Ioo 0 t from fun h => hr' h.1)]
      dsimp only [f]
      rw [hb _ hr₀,hF _ hr₀,pairing_eq_of_ae (hd.add hp)]
      simp [pairing]
    · rw [indicator_of_notMem hr,indicator_of_notMem (show r ∉ Ioo 0 t from
        fun h => hr ⟨hs.trans h.1,h.2⟩)]
  have hq : Ioo s t =ᵐ[μ] Ioo 0 t := by
    filter_upwards [hμ] with r hr
    exact ⟨fun h => ⟨hr,h.2⟩,fun h => ⟨hs.trans hr,h.2⟩⟩
  refine ⟨?_, (integrableOn_congr_set_ae hq).mpr hi.2.1, ?_⟩
  · change IntegrableOn f _
    rw [← integrable_indicator_iff measurableSet_Ioo,hf,integrable_indicator_iff measurableSet_Ioo]
    exact hi.1
  · change pairing Ω (z t) g = pairing Ω (T.forward a h t s (z s)) g +
      (∫ r in Ioo s t, f r) + ∫ r in Ioo s t, q r ∂μ
    rw [hforward s hs.le hst,zero_add,← integral_indicator measurableSet_Ioo,hf,
      integral_indicator measurableSet_Ioo,setIntegral_congr_set hq,hi.2.2]

/-- Tested representation for every linear energy solution, including
intervals which begin before the motion starts. -/
theorem representation (hK : Body K) (hE : Lift E) (hm : RestartNorm.LinearMild K T)
    (hp : Projected K T) (h0 : ZeroMaps K T) : RestEnergy.Representation K T E := by
  intro a ha h hh l _ F hF v hv s _ t _ hst g hg
  let z := v + wall h l E
  let b := bulk h l E
  let μ := (drive h hh).measure
  have : IsProbabilityMeasure μ := probability hh
  have : NullSingletonClass μ := diffuse hh
  have hz : Regular (exterior K a) z := linear_regular hh hE hv
  have he : MemLp (l • E) 2 (dx (exterior K a)) :=
    ((Tested.lift_memLp hE).restrict _).const_smul _
  have hw (r : ℝ) (hr : 0 ≤ r) (hrt : r < t) :
      Formula (exterior K a) T a h μ z b F (l • E) r t g :=
    variation hm hp ha (speed_start hh) hh.1 prob_le_one hr hrt hz he
      (bulk_mem hh hE) (hF.local_two t (hr.trans_lt hrt)) (linear_work hK hE hh hv) hg
  change Formula (exterior K a) T a h μ z b F (l • E) s t g
  rcases le_or_gt 0 s with hs|hs
  · exact hw s hs hst
  · exact extend h0 ha (speed_start hh) (positive hh) hz.rest
      (fun r hr => by simp [b,bulk,hh.2.2.1 r hr]) hF.rest hs hst (hw 0 le_rfl)

/-- Combined section 5 interface. A single set of homogeneous response
laws suffices for both uses. -/
theorem linear (hK : Body K) (hE : Lift E) (hs : Solver K) (hm : RestartNorm.LinearMild K T)
    (hp : Projected K T) (h0 : ZeroMaps K T) :
    RestEnergy.Existence K E ∧ RestEnergy.Representation K T E :=
  ⟨existence hK hE hs hp.impulses,representation hK hE hm hp h0⟩

end Finn.LiftMild
