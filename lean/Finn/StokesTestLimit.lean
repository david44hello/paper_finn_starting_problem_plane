-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.DuhamelForwardStokes
public import Finn.VolterraJointSmooth
public import Finn.GraphVelocity
public import Finn.DualMildLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.StokesTestLimit

open DuhamelForward (test_mem div_lap primitive_of_stokes)
open DualMild (Probe pairing_comm)
open VolterraSpace (Good free)
open AnnulusBuild (zero_speed)

/-! A zero-lag gradient trace for smooth solenoidal Stokes tests.
First move the equation onto a compact solenoidal datum by symmetry.
Solenoidal density in L² then permits arbitrary spatial tests, including
their derivatives. The differentiated time integral lives in Lᵖ itself
for 1 < p ≤ 2 by the integrable half-power bound in (ds). -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a t p : ℝ} {f g : Field}

private theorem good (hg : Probe Ω g) (p : ℝ) : Good Ω p g :=
  ⟨test_mem hg.1 _, (Geometry.datum_of_smoothTest hg.1 hg.2).2⟩

private theorem lap_probe (hg : Probe Ω g) : Probe Ω (lap g) :=
  ⟨AnnulusBuild.test_lap hg.1, div_lap hg.1 hg.2⟩

private theorem symmetry (A : VolterraJoint.Operators K T P) (op : WindowInputs K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < t)
    (hf : Probe (exterior K a) f) (hg : Probe (exterior K a) g) :
    pairing (exterior K a) (T.forward a 0 t 0 f) g =
      pairing (exterior K a) (T.forward a 0 t 0 g) f := by
  have hm := DualMild.forward_datum A.window A.compose ha zero_speed ht
    (Geometry.datum_of_smoothTest hf.1 hf.2)
  have he := ((op.frozen A.body).duality a ha 0 zero_speed 0 t ht 2 le_rfl 2 le_rfl g
    (test_mem hg.1 _)).1 false f (good hf 2)
      (EnergyTest.inner_integrable hm.1 (DualMild.smooth_mem hg.1))
  have hp : T.forward a 0 t 0 (P a g) =ᵐ[dx (exterior K a)] T.forward a 0 t 0 g :=
    (op.stokes_restart a ha 2 one_lt_two le_rfl).projected t ht g g (good hg 2)
      EventuallyEq.rfl false 0
  simp only [Window.flow, Bool.false_eq_true, ↓reduceIte, Bool.not_false, neg_neg,
    VolterraTop.frozen] at he
  rw [he, pairing_comm, VolterraBridge.congr_left hp]

variable (A : VolterraJoint.Operators K T P) (op : WindowInputs K T P)
  (ha : a ∈ Ioc (0:ℝ) (1/4))
  (hs : ∀ f, MemLp f 4 (dx (exterior K a)) → Solenoidal (exterior K a) f →
    let Ω := exterior K a
    let V := fun t => T.forward a 0 t 0 f
    MildWeak.Equation Ω 0 0 V ∧ MildWeak.Trace Ω 0 V (pairing Ω f))

include A op ha hs in
private theorem probe_step (ht : 0 < t) (hg : Probe (exterior K a) g)
    (hf : Probe (exterior K a) f) :
    let Ω := exterior K a
    let F := fun r => pairing Ω (T.forward a 0 r 0 (lap g)) f
    IntegrableOn F (Ioo 0 t) ∧
      pairing Ω (T.forward a 0 t 0 g) f = pairing Ω g f + ∫ r in Ioo 0 t, F r := by
  intro Ω F
  obtain ⟨he,h₀⟩ := hs f (test_mem hf.1 _) (good hf 2).2
  have H := primitive_of_stokes he h₀ hg.1 hg.2
  have heq : (fun r => pairing Ω (T.forward a 0 r 0 f) (lap g))
      =ᵐ[volume.restrict (Ioo 0 t)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact symmetry A op ha hr.1 hf (lap_probe hg)
  refine ⟨(H.integrable t ht).congr heq, ?_⟩
  rw [symmetry A op ha ht hg hf, H.eqn t ht, integral_congr_ae heq, pairing_comm Ω f g]

include A op ha hs in
/-- The velocity formula tested on all of L², including compact fields
whose divergence need not vanish. -/
theorem velocity_step (ht : 0 < t) (hg : Probe (exterior K a) g)
    (hf : MemLp f 2 (dx (exterior K a))) :
    let Ω := exterior K a
    let F := fun r => pairing Ω (T.forward a 0 r 0 (lap g)) f
    IntegrableOn F (Ioo 0 t) ∧
      pairing Ω (T.forward a 0 t 0 g) f = pairing Ω g f + ∫ r in Ioo 0 t, F r := by
  intro Ω
  let Y := fun r => T.forward a 0 r 0 (lap g)
  have hg' := Geometry.datum_of_smoothTest hg.1 hg.2
  have hl := Geometry.datum_of_smoothTest (lap_probe hg).1 (lap_probe hg).2
  have hY (r : ℝ) (hr : 0 < r) : Datum Ω (Y r) :=
    DualMild.forward_datum A.window A.compose ha zero_speed hr hl
  obtain ⟨C,hC,_,hb⟩ := A.uniform ha zero_speed 0 ht
  let M := C * eLpNorm (lap g) 2 (dx Ω)
  have hM : M < ⊤ := ENNReal.mul_lt_top hC hl.1.eLpNorm_lt_top
  have hI : volume (Ioo 0 t) < ⊤ := by rw [Real.volume_Ioo]; finiteness
  refine (fun h => And.intro h.1 h.2.2) (DualMild.extend (GraphApprox.velocity A.body ha.1)
    (ENNReal.mul_lt_top hM hI)
    (DualMild.forward_datum A.window A.compose ha zero_speed ht hg') hg'
    (Y := Y) ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => hY r hr.1)
    (fun q hq => ?_) hf)
  obtain ⟨hi,he⟩ := probe_step A op ha hs ht hg hq
  refine ⟨hi, ?_, he⟩
  have hq' := DualMild.smooth_mem hq.1
  rw [mul_right_comm, ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hy : eLpNorm (Y r) 2 (dx Ω) ≤ M := by
    simpa only [Y,add_zero] using hb _ hl r ⟨hr.1,hr.2.le⟩
  have h := Window.pairing_le (f := Y r) (g := q) (Ω := Ω)
    Real.HolderConjugate.two_two (by simpa using (hY r hr.1).1)
    (by simpa using hq'.eLpNorm_lt_top)
  rw [ENNReal.ofReal_ofNat] at h
  exact h.trans (mul_le_mul_left hy _)

section Gradient

variable [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hp' : p ≤ 2)

include A ha hp hp' in
/-- The half-power singularity at zero is integrable in the spatial Lᵖ norm. -/
theorem integrable_gradient (ht : 0 < t) (hg : Probe (exterior K a) g)
    (i : Fin 2) :
    IntegrableOn (free K T a p true i g) (Ioo 0 t) := by
  have hm := A.low.orbit a ha p hp hp' true i g (good hg p)
  obtain ⟨C,_,hb⟩ := VolterraSpace.free_bound A.stokes hp hp' true
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr
    (by norm_num : (-1:ℝ) < -(1/2:ℝ))
  refine ((hi.integrable.const_mul C).mul_const ‖VolterraSpace.pack (exterior K a) p g‖).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact hb a ha i r hr.1 g (good hg p)

include A op ha hs hp hp' in
/-- The differentiated formula in Lᵖ. Only the compact spatial test is
differentiated in the velocity formula, so no commutation between the
Stokes semigroup and a spatial derivative is assumed. -/
theorem gradient_step (ht : 0 < t) (hg : Probe (exterior K a) g) (i : Fin 2) :
    free K T a p true i g t = VolterraSpace.pack (exterior K a) p (Dx i g) +
      ∫ r in Ioo 0 t, free K T a p true i (lap g) r := by
  let Ω := exterior K a
  let W := free K T a p true i (lap g)
  let w := VolterraSpace.pack Ω p (Dx i g) + ∫ r in Ioo 0 t, W r
  have hi : IntegrableOn W (Ioo 0 t) := integrable_gradient A ha hp hp' ht (lap_probe hg) i
  have ho := VolterraBridge.open_domain A.body a
  have hu := A.interior.free ha ht hp hp' (good hg p)
  have hD := test_mem (Tested.smooth_Dx hg.1 i) (ENNReal.ofReal p)
  have : IsFiniteMeasureOnCompacts (dx Ω) := by unfold dx; infer_instance
  apply Lp.ext
  refine (VolterraSpace.free_ae A.stokes hp hp' ha (good hg p) ht true i).trans ?_
  refine VolterraBridge.identify ho hu
    ((Lp.memLp w).locallyIntegrable (Fact.out : 1 ≤ ENNReal.ofReal p)) i ?_
  intro φ hφ
  have hm := test_mem hφ (ENNReal.ofReal (Real.conjExponent p))
  let L := VolterraTop.observe hp hm
  have hL : L w = pairing Ω w φ := VolterraTop.observe_ae hp hm EventuallyEq.rfl
  have h₀ : L (VolterraSpace.pack Ω p (Dx i g)) = pairing Ω (Dx i g) φ := by
    rw [VolterraSpace.pack_eq hD]
    exact VolterraTop.observe_ae hp hm hD.coeFn_toLp
  have hc : ContDiffOn ℝ 1 g Ω := (hg.1.1.of_le (by simp)).contDiffOn
  rw [← hL]
  unfold w
  rw [map_add, h₀, ← L.integral_comp_comm hi,
    VolterraBridge.parts ho hc hφ, (velocity_step A op ha hs ht hg
      (DualMild.smooth_mem (Tested.smooth_Dx hφ i))).2, neg_add, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (VolterraTop.observe_ae hp hm
    (VolterraSpace.free_ae A.stokes hp hp' ha (good (lap_probe hg) p) hr.1 true i)).trans
      (VolterraBridge.parts ho (A.interior.free ha hr.1 hp hp' (good (lap_probe hg) p)) hφ i)

include A op ha hs hp hp' in
/-- Strong convergence on the positive time side in every low exponent. -/
theorem gradient_limit (hg : Probe (exterior K a) g) (i : Fin 2) :
    Tendsto (free K T a p true i g) (𝓝[>] 0)
      (𝓝 (VolterraSpace.pack (exterior K a) p (Dx i g))) := by
  let W := free K T a p true i (lap g)
  have hi : IntegrableOn W (Icc (0:ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact integrable_gradient A ha hp hp' zero_lt_one (lap_probe hg) i
  have hc := intervalIntegral.continuousOn_primitive hi 0 ⟨le_rfl,zero_le_one⟩
  have h : Tendsto (fun t => ∫ r in Ioc 0 t, W r) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using hc.mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
  have H := h.const_add (VolterraSpace.pack (exterior K a) p (Dx i g))
  rw [add_zero] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [integral_Ioc_eq_integral_Ioo, gradient_step A op ha hs hp hp' ht hg i]

end Gradient

/-- The zero-speed velocity equation and its trace suffice for both Stokes
laws. Pair the strong Lᵖ limit at p = 4/3 with the given L⁴ field. -/
theorem pairing {K : Set Plane} {T : Evolution} {P : Window.Projection}
    (A : VolterraJoint.Operators K T P) (op : WindowInputs K T P)
    (hs : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ f, MemLp f 4 (dx (exterior K a)) →
      Solenoidal (exterior K a) f →
      let Ω := exterior K a
      let V := fun t => T.forward a 0 t 0 f
      MildWeak.Equation Ω 0 0 V ∧ MildWeak.Trace Ω 0 V (Finn.pairing Ω f)) :
    DuhamelForward.StokesLaws K T := by
  refine ⟨hs, ?_⟩
  intro a ha f hf _ Ω g hg hd
  have hp : (1:ℝ) < 4/3 := by norm_num
  let := VolterraSpace.exponent_fact hp
  have hf' : MemLp f (ENNReal.ofReal (Real.conjExponent (4/3))) (dx Ω) := by
    rw [show Real.conjExponent (4/3) = 4 by norm_num [Real.conjExponent],
      ENNReal.ofReal_ofNat]
    exact hf
  let L := VolterraTop.observe hp hf'
  have ht := (L.continuous.tendsto _).comp
    (gradient_limit A op ha (hs a ha) hp (by norm_num) ⟨hg,hd⟩ 0)
  have hm := test_mem (Tested.smooth_Dx hg 0) (ENNReal.ofReal (4/3))
  have h₀ : L (VolterraSpace.pack Ω (4/3) (Dx 0 g)) = Finn.pairing Ω f (Dx 0 g) := by
    rw [VolterraSpace.pack_eq hm, pairing_comm]
    exact VolterraTop.observe_ae hp hf' hm.coeFn_toLp
  rw [h₀] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [pairing_comm Ω f]
  exact VolterraTop.observe_ae hp hf'
    (VolterraSpace.free_ae A.stokes hp (by norm_num) ha (good ⟨hg,hd⟩ _) ht' true 0)

end Finn.StokesTestLimit
