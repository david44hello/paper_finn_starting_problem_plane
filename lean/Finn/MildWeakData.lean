-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakSpace
public import Finn.FreeLiftContinuity
public import Finn.SmoothingIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! Single-datum fundamental solution laws. The input time r lies
strictly before b. The test can be nonzero at r. Continuity is only at
positive lag, including for the distributional divergence datum. -/

def Response (r b : ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ContinuousOn f (Ioo r b) ∧ IntegrableOn f (Ioo r b) ∧ (∫ t in Ioo r b, f t) = c

/-- The three laws are entirely about the evolution operators. In the
last one, integration by parts in the initial datum cancels the minus
sign of the time endpoint. -/
structure Laws (K : Set Plane) (T : Evolution) : Prop where
  forward : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
    ∀ r b : ℝ, r < b → ∀ φ, Test (exterior K a) (Iio b) φ →
    ∀ f, MemLp f 4 (dx (exterior K a)) → Solenoidal (exterior K a) f →
      Response r b (fun t => pairing (exterior K a) (T.forward a h t r f) (adj h φ t))
        (-pairing (exterior K a) f (φ r))
  projected : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
    ∀ r b : ℝ, r < b → ∀ φ, Test (exterior K a) (Iio b) φ →
    ∀ f, MemLp f 2 (dx (exterior K a)) →
      Response r b (fun t => pairing (exterior K a) (T.projected a h t r f) (adj h φ t))
        (-pairing (exterior K a) f (φ r))
  divergence : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h : Speed, Continuous h → MeasurableSpeed h →
    ∀ r b : ℝ, r < b → ∀ φ, Test (exterior K a) (Iio b) φ →
    ∀ F, MemLp F 2 (dx (exterior K a)) →
      Response r b (fun t => pairing (exterior K a) (T.divergence a h t r F) (adj h φ t))
        (stress (exterior K a) F (φ r))

variable {K : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
  {Q : Window.Projection} {s b : ℝ} {φ : Flow}

/-- Applied fields in the original grouping of the tested Duhamel law. -/
def bulk (T : Evolution) (E : Field) (P : Trajectory) (t r : ℝ) :=
  T.divergence P.a P.h t r (P.F r) + T.projected P.a P.h t r (Weak.source P E r)

def impulse (T : Evolution) (E : Field) (P : Trajectory) (t r : ℝ) :=
  T.projected P.a P.h t r (P.lam • E)

def initial (T : Evolution) (E : Field) (P : Trajectory) (s t : ℝ) :=
  T.forward P.a P.h t s (P.z E s)

def kernel (Ω : Set Plane) (g : Flow) (U : ℝ → Flow) (t r : ℝ) := pairing Ω (U t r) (g t)

private theorem extend {Ω : Set Plane} (hφ : Test Ω (Ioo s b) φ) : Test Ω (Iio b) φ :=
  ⟨hφ.1, hφ.2.1, fun _ h => ⟨(hφ.2.2.1 h).1.2, (hφ.2.2.1 h).2⟩, hφ.2.2.2⟩

theorem initial_law (hl : Laws K T) (hE : Lift E) (hp : P.Solution K T E)
    (hs : s ∈ P.I) (hsb : s < b) (hφ : Test (exterior K P.a) (Ioo s b) φ) :
    Response s b (fun t => pairing (exterior K P.a) (initial T E P s t) (adj P.h φ t)) 0 := by
  have h := hl.forward P.a hp.1 P.h (FreeLift.continuous_speed hp.2.2.1)
    (Tested.speed hp.2.2.1) s b hsb φ (extend hφ) (P.z E s)
    (Tested.z_memLp hE hp hs) (hp.2.2.2.2.2.1 s hs)
  have he : pairing (exterior K P.a) (P.z E s) (φ s) = 0 := by
    simp [pairing, (smooth_of_test hφ).probe.zero (show s ∉ Ioo s b from left_notMem_Ioo)]
  rw [he, neg_zero] at h
  exact h

theorem impulse_law (hl : Laws K T) (hE : Lift E) (hp : P.Solution K T E)
    (hφ : Test (exterior K P.a) (Ioo s b) φ) {r : ℝ} (hr : r < b) :
    let Ω := exterior K P.a
    Response r b (fun t => kernel Ω (adj P.h φ) (impulse T E P) t r)
      (-pairing Ω (P.lam • E) (φ r)) :=
  hl.projected P.a hp.1 P.h (FreeLift.continuous_speed hp.2.2.1)
    (Tested.speed hp.2.2.1) r b hr φ (extend hφ) _
    (((Tested.lift_memLp hE).restrict _).const_smul _)

private theorem projected_mem (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Smoothing.Projected K T Q) (hp : P.Solution K T E)
    {r t : ℝ} (hr : r < t) {f : Field} (hf : MemLp f 2 (dx (exterior K P.a))) :
    MemLp (T.projected P.a P.h t r f) 2 (dx (exterior K P.a)) := by
  obtain ⟨_,_,hQ⟩ := hq 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hQ
  obtain ⟨hm,hs,_⟩ := hQ P.a hp.1 f hf
  have hh := Tested.speed hp.2.2.1
  have he := hid P.a hp.1 P.h hh r t hr f hf
  exact (Tested.velocity_mem hw (by norm_num) (by finiteness) hp.1 hh hr hm hs).1.ae_eq he.symm

/-- Split the mild bulk pairing only at a good source time. Neither
summand needs a joint measurability hypothesis. -/
theorem bulk_law (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Smoothing.Projected K T Q) (hl : Laws K T) (hE : Lift E)
    (hp : P.Solution K T E) (hb : b ∈ P.I) (hφ : Test (exterior K P.a) (Ioo s b) φ) :
    let Ω := exterior K P.a
    ∀ᵐ r ∂volume.restrict (Ioo s b),
      Response r b (fun t => kernel Ω (adj P.h φ) (bulk T E P) t r)
        (stress Ω (P.F r) (φ r) - pairing Ω (Weak.source P E r) (φ r)) := by
  let Ω := exterior K P.a
  have hc := FreeLift.continuous_speed hp.2.2.1
  have hh := Tested.speed hp.2.2.1
  have hg := (smooth_of_test hφ).adj hc
  filter_upwards [Tested.stress_memLp_ae hp hb s, ae_restrict_mem measurableSet_Ioo] with r hf hr
  have hu : MemLp (Weak.source P E r) 2 (dx Ω) := (Tested.source_memLp hE P r).restrict _
  let d t := pairing Ω (T.divergence P.a P.h t r (P.F r)) (adj P.h φ t)
  let u t := pairing Ω (T.projected P.a P.h t r (Weak.source P E r)) (adj P.h φ t)
  have hd : Response r b d (stress Ω (P.F r) (φ r)) :=
    hl.divergence P.a hp.1 P.h hc hh r b hr.2 φ (extend hφ) _ hf
  have hv : Response r b u (-pairing Ω (Weak.source P E r) (φ r)) :=
    hl.projected P.a hp.1 P.h hc hh r b hr.2 φ (extend hφ) _ hu
  have he : EqOn (fun t => kernel Ω (adj P.h φ) (bulk T E P) t r) (fun t => d t + u t)
      (Ioo r b) := by
    intro t ht
    have hd' := Tested.divergence_mem hw hp.1 hh ht.1 hf
    have hu' := projected_mem hw hq hid hp ht.1 hu
    exact Tested.pairing_add (Tested.integrable_inner hd' (hg.mem 2 t))
      (Tested.integrable_inner hu' (hg.mem 2 t))
  have hae : (fun t => kernel Ω (adj P.h φ) (bulk T E P) t r) =ᵐ[volume.restrict (Ioo r b)]
      (fun t => d t + u t) := ae_restrict_of_forall_mem measurableSet_Ioo (fun _ ht => he ht)
  refine ⟨(hd.1.add hv.1).congr he, (hd.2.1.add hv.2.1).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hd.2.1 hv.2.1, hd.2.2, hv.2.2, sub_eq_add_neg]

end Finn.MildWeak
