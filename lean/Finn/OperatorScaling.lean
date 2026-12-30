-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMild
public import Finn.ScaleProof
public import Finn.HolderTests
public import Finn.VolterraSpatial

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Operator

open Window
variable {K Ω : Set Plane} {T : Evolution} {P : Projection} {a t s : ℝ}
  {u v g f : Field} {h : Speed} {F : Force}

/-- The L² solenoidal tests suffice for fields already known to have zero
normal trace. Approximation here is for an arbitrary dual vector. -/
theorem tests (ho : IsOpen Ω) (hd : DualMild.Density Ω)
    (hu : Datum Ω u) (hv : Datum Ω v)
    (he : ∀ g, DualMild.Probe Ω g → pairing Ω u g = pairing Ω v g) :
    u =ᵐ[dx Ω] v := by
  have : IsFiniteMeasureOnCompacts (dx Ω) := by unfold dx; infer_instance
  refine Holder.ae_of_tests ho (hu.1.locallyIntegrable one_le_two)
    (hv.1.locallyIntegrable one_le_two) fun g hg => ?_
  obtain ⟨_,_,_,hG,_,h⟩ := DualMild.approximate hd (DualMild.smooth_mem hg)
  exact tendsto_nhds_unique ((h u hu).congr fun n => he _ (hG n)) (h v hv)

theorem sol_scale (hu : Solenoidal Ω u) (c : ℝ) : Solenoidal Ω (c • u) := by
  intro φ hφ
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    integral_const_mul, hu φ hφ, mul_zero]

theorem pairing_scale (Ω : Set Plane) (u g : Field) (c : ℝ) :
    pairing Ω (c • u) g = c * pairing Ω u g := by
  simp only [pairing, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

theorem forward_pair (hw : Window K T) (hd : Duality K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hu : MemLp u 4 (dx (exterior K a)))
    (hs : Solenoidal (exterior K a) u) (hg : SmoothTest (exterior K a) g) :
    pairing (exterior K a) (T.forward a h t s u) g =
      pairing (exterior K a) u (T.adjoint a h t s (P a g)) := by
  have hm : MemLp g (4/3) (dx (exterior K a)) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  have hmg : MemLp g (ENNReal.ofReal (Real.conjExponent 4)) (dx (exterior K a)) := by
    rw [show ENNReal.ofReal (Real.conjExponent 4) = 4/3 by
      norm_num [Real.conjExponent, ENNReal.ofReal_div_of_pos]]
    exact hm
  have hv := (Finn.Tested.velocity_mem hw (by norm_num) (by finiteness) ha hh hst hu hs).1
  have := Finn.Tested.conjugate
  have he := (hd a ha h hh s t hst 4 (by norm_num) 4 le_rfl g hmg).1 false u
    ⟨by simpa using hu, hs⟩ (Finn.Tested.integrable_inner hv hm)
  simpa only [flow, Bool.not_false, Bool.false_eq_true, ↓reduceIte, neg_neg] using he

theorem stress_pair (hw : Window K T) (hd : Duality K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hf : MemLp F 2 (dx (exterior K a)))
    (hg : MemLp g 2 (dx (exterior K a))) :
    pairing (exterior K a) (T.divergence a h t s F) g =
      -(∫ y, pair (F y) (grad (T.adjoint a h t s (P a g)) y) ∂dx (exterior K a)) := by
  have hm := Finn.Tested.divergence_mem hw ha hh hst hf
  exact (hd a ha h hh s t hst 2 le_rfl 2 le_rfl g
    (by norm_num [Real.conjExponent]; exact hg)).2 F (by simpa using hf)
      (Finn.Tested.integrable_inner hm hg)

theorem projected_datum (hw : Window K T) (hc : Composition K T) (hp : Helmholtz K P)
    (hl : Finn.Tested.ProjectionLaws K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hf : MemLp f 2 (dx (exterior K a))) :
    Datum (exterior K a) (T.projected a h t s f) := by
  obtain ⟨_,_,hP⟩ := hp 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hP
  obtain ⟨hm,hs,_⟩ := hP a ha f hf
  exact DualMild.datum_congr (DualMild.forward_datum hw hc ha hh hst ⟨hm,hs⟩)
    ((hl a ha h hh s t hst).2 f hf).symm

/-- Linearity in the one scalar used for normalization follows from the
two duality identities. No linearity of the given representatives is needed. -/
theorem homogeneity (hK : Body K) (hw : Window K T) (hc : Composition K T)
    (hp : Helmholtz K P) (hd : Duality K T P) (hl : Finn.Tested.ProjectionLaws K T P)
    (hden : ∀ a ∈ Ioc (0:ℝ) (1/4), DualMild.Density (exterior K a)) :
    Homogeneity K T := by
  have : ∀ a, IsFiniteMeasureOnCompacts (dx (exterior K a)) := by
    intro a; unfold dx; infer_instance
  constructor
  · intro a ha h hh s t hst c _ u hu hs
    have hm {f : Field} := Finn.Tested.velocity_mem hw (p := 4) (f := f) (by norm_num) (by finiteness) ha hh hst
    have := this a
    refine Holder.ae_of_tests (VolterraBridge.open_domain hK a)
      ((hm (hu.const_smul c) (sol_scale hs c)).1.locallyIntegrable (by norm_num))
      (((hm hu hs).1.const_smul c).locallyIntegrable (by norm_num)) ?_
    intro g hg
    rw [forward_pair hw hd ha hh hst (hu.const_smul c) (sol_scale hs c) hg,
      pairing_scale, pairing_scale, forward_pair hw hd ha hh hst hu hs hg]
  · intro a ha h hh s t hst c _ u hu
    have hv := projected_datum hw hc hp hl ha hh hst hu
    refine tests (VolterraBridge.open_domain hK a) (hden a ha)
      (projected_datum hw hc hp hl ha hh hst (hu.const_smul c))
      ⟨hv.1.const_smul c,sol_scale hv.2 c⟩ fun g hg => ?_
    have hq := (Finn.Tested.duality_of_window hw hp hd hl).projected a ha h hh s t hst g hg.1 hg.2
    rw [(hq _ (hu.const_smul c)).2,pairing_scale,pairing_scale,(hq _ hu).2]
  · intro a ha h hh s t hst c _ F hF
    have := this a
    refine Holder.ae_of_tests (VolterraBridge.open_domain hK a)
      ((Finn.Tested.divergence_mem hw ha hh hst (hF.const_smul c)).locallyIntegrable one_le_two)
      (((Finn.Tested.divergence_mem hw ha hh hst hF).const_smul c).locallyIntegrable one_le_two) ?_
    intro g hg
    rw [stress_pair hw hd ha hh hst (hF.const_smul c) (DualMild.smooth_mem hg),
      pairing_scale, stress_pair hw hd ha hh hst hF (DualMild.smooth_mem hg)]
    simp only [Pi.smul_apply,pair,real_inner_smul_left,← Finset.mul_sum,integral_const_mul,mul_neg]

end Finn.Operator
