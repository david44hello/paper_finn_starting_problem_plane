-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelForwardStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.DuhamelForward
open FixedDomain

/-! Transport the qualitative zero-speed inputs from the single reference
domain. No continuity with respect to the obstacle scale is needed. -/

structure ReferenceLaws (K : Set Plane) (S : FixedDomain.Semigroup) : Prop where
  velocity : ∀ f, MemLp f 4 (dx Kᶜ) → Solenoidal Kᶜ f →
    MildWeak.Equation Kᶜ 0 0 (fun t => S t f) ∧
    MildWeak.Trace Kᶜ 0 (fun t => S t f) (pairing Kᶜ f)
  gradient : ∀ f, MemLp f 4 (dx Kᶜ) → Solenoidal Kᶜ f →
    ∀ g : Field, SmoothTest Kᶜ g → (∀ y, divV g y = 0) →
    Tendsto (fun t => pairing Kᶜ f (Dx 0 (S t g))) (𝓝[>] 0) (𝓝 (pairing Kᶜ f (Dx 0 g)))

variable {K : Set Plane} {T : Evolution} {S : FixedDomain.Semigroup}
  {a t : ℝ} {f g : Field}

private theorem mem_scale (ha : 0 < a) (x : Plane) : a • x ∈ exterior K a ↔ x ∈ Kᶜ := by
  change (a • x ∉ (fun y : Plane => a • y) '' K) ↔ x ∉ K
  apply not_congr
  constructor
  · rintro ⟨y,hy,h⟩
    have he : y = x := by
      simpa only [inv_smul_smul₀ ha.ne'] using congrArg (fun z : Plane => a⁻¹ • z) h
    exact he ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

private theorem pull_test (ha : 0 < a) (hg : SmoothTest (exterior K a) g)
    (hd : ∀ y, divV g y = 0) :
    SmoothTest Kᶜ (pull a g) ∧ ∀ y, divV (pull a g) y = 0 := by
  have hc : IsCompact ((fun x : Plane => a⁻¹ • x) '' tsupport g) :=
    hg.2.1.image (by fun_prop)
  have hs : tsupport (pull a g) ⊆ (fun x : Plane => a⁻¹ • x) '' tsupport g := by
    exact closure_minimal (fun y hy =>
      ⟨a • y, subset_tsupport g hy, inv_smul_smul₀ ha.ne' y⟩) hc.isClosed
  refine ⟨⟨hg.1.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Plane => a • x)),
    hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [← mem_scale ha, smul_inv_smul₀ ha.ne']
    exact hg.2.2 hy
  · intro y
    simp only [divV, directionScaling _ ha, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show ∑ i, Dx i g (a • y) i = 0 from hd _, mul_zero]

private theorem pull_lap (ha : 0 < a) (hg : SmoothTest (exterior K a) g) :
    lap (pull a g) = a^2 • pull a (lap g) := by
  have h (i : Fin 2) : Dx i (pull a g) = a • pull a (Dx i g) :=
    funext fun x => directionScaling _ ha _ _ x
  funext y
  change (∑ i, Dx i (Dx i (pull a g)) y) = a^2 • ∑ i, Dx i (Dx i g) (a • y)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : ContDiff ℝ ∞ (pull a (Dx i g)) :=
    (Tested.smooth_Dx hg i).1.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Plane => a • x))
  rw [h, Dx, fderiv_const_smul (hm.differentiable (by simp) y)]
  change a • Dx i (pull a (Dx i g)) y = _
  rw [directionScaling _ ha, smul_smul, sq]

private theorem pairing_pull (hK : Body K) (ha : 0 < a) (f g : Field) :
    pairing (exterior K a) f g = a^2 * pairing Kᶜ (pull a f) (pull a g) := by
  let w := fun x => inner ℝ (f x) (g x)
  have hi : Kᶜ.indicator (fun x => w (a • x)) =
      fun x => (exterior K a).indicator w (a • x) := by
    funext x
    by_cases hx : x ∈ Kᶜ
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_scale ha x).mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (mem_scale ha x).mp hx)]
  have he := Measure.integral_comp_smul_of_nonneg volume ((exterior K a).indicator w) a
    (hR := ha.le)
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane, Module.finrank_prod], smul_eq_mul] at he
  change (∫ x in exterior K a, w x) = a^2 * ∫ x in Kᶜ, w (a • x)
  rw [← integral_indicator (VolterraBridge.open_domain hK a).measurableSet,
    ← integral_indicator hK.2.2.1.isClosed.measurableSet.compl, hi, he,
    mul_inv_cancel_left₀ (pow_ne_zero 2 ha.ne')]

private theorem pairing_dx (hK : Body K) (ha : 0 < a) (f g : Field) :
    pairing (exterior K a) f (Dx 0 g) =
      a * pairing Kᶜ (pull a f) (Dx 0 (pull a g)) := by
  rw [pairing_pull hK ha]
  simp only [pairing, directionScaling _ ha, real_inner_smul_right, integral_const_mul]
  rw [← mul_assoc, ← sq]
  rfl

private theorem scaled_pairing (hK : Body K) (hsc : StokesScaling K T S)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hf : MemLp f 4 (dx (exterior K a)))
    (hs : Solenoidal (exterior K a) f) (ht : 0 < t) (g : Field) :
    pairing (exterior K a) (T.forward a 0 t 0 f) g =
      a^2 * pairing Kᶜ (S (t/a^2) (pull a f)) (pull a g) := by
  have he := hsc a ha 0 t ht 4 (by norm_num) f (by simpa using hf) hs
  rw [sub_zero] at he
  rw [pairing_pull hK ha.1]
  refine congrArg (a^2 * ·) (setIntegral_congr_fun hK.2.2.1.isClosed.measurableSet.compl ?_)
  intro y hy
  exact congrArg (fun v => inner ℝ v (pull a g y)) (he hy)

private theorem scaled_time (ha : 0 < a) :
    Tendsto (fun t : ℝ => t/a^2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).div_const (a^2))
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht (pow_pos ha 2)

/-- It suffices to impose both laws once, on the reference exterior Kᶜ.
For the realization in `WindowInputs`, the scaling premise is supplied
by `FixedDomain.Data.stokesScaling`. -/
theorem StokesLaws.of_scaling (hK : Body K) (hsc : StokesScaling K T S)
    (hS : ReferenceLaws K S) : StokesLaws K T := by
  have mem {a : ℝ} (ha : 0 < a) {f : Field} (hf : MemLp f 4 (dx (exterior K a))) :
      MemLp (pull a f) 4 (dx Kᶜ) := by
    simpa using pull_memLp (normScaling K) ha (by norm_num : (1:ℝ) < 4) (by simpa using hf)
  constructor
  · intro a ha f hf hs Ω V
    obtain ⟨he,ht⟩ := hS.velocity _ (mem ha.1 hf) (normalScaling hK a ha.1 f hs)
    have hpair {u : ℝ} (hu : 0 < u) := scaled_pairing hK hsc ha hf hs hu
    constructor
    · intro t hpos g hg hd
      obtain ⟨hg',hd'⟩ := pull_test ha.1 hg hd
      have h := he (t/a^2) (div_pos hpos (pow_pos ha.1 2)) _ hg' hd'
      have hl : pairing Kᶜ (S (t/a^2) (pull a f)) (lap (pull a g)) =
          pairing (exterior K a) (V t) (lap g) := by
        unfold V
        rw [pull_lap ha.1 hg, hpair hpos]
        simp only [pairing, Pi.smul_apply, real_inner_smul_right, integral_const_mul]
      have hh := (h.comp t ((hasDerivAt_id' t).div_const (a^2))).const_mul (a^2)
      simp only [Pi.zero_apply, zero_mul, add_zero, hl] at hh ⊢
      rw [mul_left_comm, one_div, mul_inv_cancel₀ (pow_ne_zero 2 ha.1.ne'), mul_one] at hh
      refine hh.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hpos] with u hu using hpair hu g
    · intro g hg hd
      obtain ⟨hg',hd'⟩ := pull_test ha.1 hg hd
      change Tendsto _ _ (𝓝 (pairing (exterior K a) f g))
      rw [pairing_pull hK ha.1]
      refine (((ht _ hg' hd').comp (scaled_time ha.1)).const_mul (a^2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu using (hpair hu g).symm
  · intro a ha f hf hs Ω g hg hd
    obtain ⟨hg',hd'⟩ := pull_test ha.1 hg hd
    have h := hS.gradient _ (mem ha.1 hf) (normalScaling hK a ha.1 f hs) _ hg' hd'
    change Tendsto _ _ (𝓝 (pairing (exterior K a) f (Dx 0 g)))
    rw [pairing_dx hK ha.1]
    refine ((h.comp (scaled_time ha.1)).const_mul a).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have he := hsc a ha 0 u hu 2 (by norm_num) g (test_mem hg _)
      (Geometry.datum_of_smoothTest hg hd).2
    rw [sub_zero] at he
    have hx : Dx 0 (pull a (T.forward a 0 u 0 g)) =ᵐ[dx Kᶜ] Dx 0 (S (u/a^2) (pull a g)) :=
      VolterraRestart.agree_of_eqOn hK.2.2.1.isClosed.isOpen_compl he true 0
    dsimp only [Function.comp_apply, Ω]
    rw [pairing_dx hK ha.1]
    exact congrArg (a * ·) (integral_congr_ae
      (hx.symm.mono fun y hy => congrArg (inner ℝ (pull a f y)) hy))

/-- Apply the scaling result to the witness of `WindowInputs.realization`. -/
theorem StokesLaws.of_realization {D : FixedDomain.Data} (hK : Body K)
    (he : T = D.evolution K) (hr : ReferenceLaws K D.stokes) : StokesLaws K T := by
  subst T
  exact StokesLaws.of_scaling hK (D.stokesScaling K) hr

end Finn.DuhamelForward
