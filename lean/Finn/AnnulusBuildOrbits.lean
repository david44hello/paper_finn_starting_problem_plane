-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusBuildIntegral
public import Finn.TestedDual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.AnnulusBuild

/-! Individual homogeneous solutions provide the integrands. For the
projected evolution the equation follows by applying the forward law
to the Helmholtz projection in L⁴. Its initial trace is tested before
projection, as in MildWeak.SpatialLaws. -/

structure Source (Ω : Set Plane) (f : Flow) : Prop where
  two : ∀ u, MemLp (f u) 2 (dx Ω)
  four : ∀ u, MemLp (f u) 4 (dx Ω)
  cont : Continuous (fun u => pack Ω (f u))

/-- Right continuity of the projected propagator along a continuous L⁴ datum
at fixed final time. Only positive lags are used. There is no hypothesis
on time integrals, on a combined solution, or on its time derivative. -/
def ProjectedRight (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, Continuous h → MeasurableSpeed h →
    ∀ t : ℝ, ∀ f, Source (exterior K a) f →
      ∀ u < t, Tendsto (fun r => pack (exterior K a) (T.projected a h t r (f r)))
        (𝓝[>] u) (𝓝 (pack (exterior K a) (T.projected a h t u (f u))))

variable {K : Set Plane} {T : Evolution} {Q : Window.Projection}
  {a s t : ℝ} {h : Speed} {v : Field} {f : Flow}

theorem forward_mem (hw : Window K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hm : MeasurableSpeed h) (ht : s < t)
    (hv : MemLp v 4 (dx (exterior K a))) (hs : Solenoidal (exterior K a) v) :
    MemLp (T.forward a h t s v) 4 (dx (exterior K a)) :=
  (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hm ht hv hs).1

theorem forward_orbit (hw : Window K T) (hc : Window.Composition K T)
    (hl : MildWeak.SpatialLaws K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : Continuous h) (hm : MeasurableSpeed h)
    (hv : MemLp v 4 (dx (exterior K a))) (hs : Solenoidal (exterior K a) v) (s : ℝ) :
    Orbit h s (fun t => pack (exterior K a) (T.forward a h t s v)) := by
  have H (t : ℝ) (ht : s < t) := forward_mem hw ha hm ht hv hs
  constructor
  · intro t ht
    apply sol_pack (H t ht)
    exact (hc.1 false 4 (by norm_num) a ha h hm s t ht v ⟨by simpa using hv,hs⟩).2.1
  · intro t ht g hg hd
    have d := (hl.forward a ha h hh hm s v hv hs).1 t ht g hg hd
    rw [rate_apply, observe_pack (test_lap hg) (H t ht),
      observe_pack (Tested.smooth_Dx hg 0) (H t ht)]
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with x hx
    exact observe_pack hg (H x hx)

private theorem projection_four (hq : Window.Helmholtz K Q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hv : MemLp v 4 (dx (exterior K a))) :
    MemLp (Q a v) 4 (dx (exterior K a)) ∧ Solenoidal (exterior K a) (Q a v) := by
  obtain ⟨_,_,H⟩ := hq 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at H
  exact ⟨(H a ha v hv).1,(H a ha v hv).2.1⟩

theorem projected_mem (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hi : Smoothing.Projected K T Q) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hm : MeasurableSpeed h) (ht : s < t)
    (hv₂ : MemLp v 2 (dx (exterior K a))) (hv : MemLp v 4 (dx (exterior K a))) :
    MemLp (T.projected a h t s v) 4 (dx (exterior K a)) := by
  obtain ⟨h₁,h₂⟩ := projection_four hq ha hv
  exact (forward_mem hw ha hm ht h₁ h₂).ae_eq (hi a ha h hm s t ht v hv₂).symm

theorem projected_orbit (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hi : Smoothing.Projected K T Q) (hc : Window.Composition K T)
    (hl : MildWeak.SpatialLaws K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : Continuous h) (hm : MeasurableSpeed h)
    (hv₂ : MemLp v 2 (dx (exterior K a))) (hv : MemLp v 4 (dx (exterior K a))) (s : ℝ) :
    Orbit h s (fun t => pack (exterior K a) (T.projected a h t s v)) := by
  obtain ⟨h₁,h₂⟩ := projection_four hq ha hv
  have H := forward_orbit hw hc hl ha hh hm h₁ h₂ s
  have he (t : ℝ) (ht : s < t) :=
    pack_congr (forward_mem hw ha hm ht h₁ h₂) (hi a ha h hm s t ht v hv₂)
  constructor
  · intro t ht
    rw [he t ht]
    exact H.sol t ht
  · intro t ht g hg hd
    rw [he t ht]
    refine (H.diff t ht g hg hd).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with x hx
    exact congrArg (observe _ g) (he x hx)

theorem projected_bound (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hi : Smoothing.Projected K T Q) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hm : MeasurableSpeed h) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, t-s ∈ Ioc 0 k → ∀ v,
    MemLp v 2 (dx (exterior K a)) → MemLp v 4 (dx (exterior K a)) →
    ‖pack (exterior K a) (T.projected a h t s v)‖ ≤ C * ‖pack (exterior K a) v‖ := by
  obtain ⟨B,_,H⟩ := hw k hk 4 (by norm_num) (ENNReal.ofReal 4) le_rfl
  obtain ⟨D,_,J⟩ := hq 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at J
  refine ⟨(ENNReal.ofReal B * ENNReal.ofReal D).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s t ht v hv₂ hv
  obtain ⟨hv',hs,hb⟩ := J a ha v hv
  have h₁ := (H a ha h hm s t ht).1 (Q a v)
  rw [Window.decay_diagonal (by norm_num), mul_one, ENNReal.ofReal_ofNat] at h₁
  have he : eLpNorm (T.projected a h t s v) 4 (dx (exterior K a)) ≤
      ENNReal.ofReal B * ENNReal.ofReal D * eLpNorm v 4 (dx (exterior K a)) := by
    rw [eLpNorm_congr_ae (hi a ha h hm s t (sub_pos.mp ht.1) v hv₂), mul_assoc]
    exact (h₁ hv' hs).1.trans (mul_le_mul_right hb _)
  rw [pack_eq (projected_mem hw hq hi ha hm (sub_pos.mp ht.1) hv₂ hv), pack_eq hv,
    Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by finiteness) hv.eLpNorm_ne_top) he

def projected (K : Set Plane) (T : Evolution) (a : ℝ) (h : Speed) (f : Flow)
    (t u : ℝ) : Four (exterior K a) :=
  pack (exterior K a) (T.projected a h t u (f u))

theorem family (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hi : Smoothing.Projected K T Q) (hc : Window.Composition K T)
    (hl : MildWeak.SpatialLaws K T) (hp : ProjectedRight K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : Continuous h) (hm : MeasurableSpeed h)
    (hf : Source (exterior K a) f) :
    Family h (fun u => pack (exterior K a) (f u)) (projected K T a h f) := by
  refine ⟨hf.cont, fun t => hp a ha h hh hm t f hf, ?_,
    fun u => projected_orbit hw hq hi hc hl ha hh hm (hf.two u) (hf.four u) u, ?_⟩
  · intro s b hsb
    obtain ⟨C,hC,H⟩ := projected_bound hw hq hi ha hm (sub_pos.mpr hsb)
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc s b) hf.cont.continuousOn
    refine ⟨C * D,mul_nonneg hC ((norm_nonneg _).trans (hD s ⟨le_rfl,hsb.le⟩)),?_⟩
    intro u hu t ht
    exact (H u t ⟨sub_pos.mpr ht.1,sub_le_sub ht.2 hu.1.le⟩ _ (hf.two u) (hf.four u)).trans
      (mul_le_mul_of_nonneg_left (hD u (Ioo_subset_Icc_self hu)) hC)
  · intro u g hg hd
    rw [observe_pack hg (hf.four u)]
    refine (hl.projected a ha h hh hm u (f u) (hf.two u) g hg hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (observe_pack hg (projected_mem hw hq hi ha hm hx (hf.two u) (hf.four u))).symm

theorem projected_test (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hi : Smoothing.Projected K T Q) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hm : MeasurableSpeed h) (hf : Source (exterior K a) f)
    (H : Family h (fun u => pack (exterior K a) (f u)) (projected K T a h f))
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (ht : s < t)
    {g : Field} (hg : SmoothTest (exterior K a) g) :
    let Ω := exterior K a
    let w := fun u => pairing Ω (T.projected a h t u (f u)) g
    IntegrableOn w (Ioo s t) μ ∧
      observe Ω g (accumulate (projected K T a h f) μ s t) = ∫ u in Ioo s t, w u ∂μ := by
  obtain ⟨ha₁,ha₂⟩ := H.tested μ ht (observe _ g)
  have he : (fun u => observe (exterior K a) g (projected K T a h f t u)) =ᵐ[μ.restrict (Ioo s t)]
      (fun u => pairing (exterior K a) (T.projected a h t u (f u)) g) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact observe_pack hg (projected_mem hw hq hi ha hm hu.2 (hf.two u) (hf.four u))
  exact ⟨ha₁.congr he,ha₂.trans (integral_congr_ae he)⟩

end Finn.AnnulusBuild
