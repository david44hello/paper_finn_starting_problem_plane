-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ContinuationPatch
public import Finn.ContinuationGlobal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Continuation.Local

variable {Ω : Set Plane} {s t b : ℝ} {x y v : Flow} {R : Flow → Flow}

/-- Put one time slab in the Banach space of trials. -/
def restrict (hx : Loc Ω x) (hs : 0 ≤ s) (t : ℝ) : Y Ω s t :=
  (mem hx hs t).toLp (Function.uncurry x)

theorem restrict_size (hx : Loc Ω x) (hs : 0 ≤ s) (t : ℝ) :
    ‖restrict hx hs t‖ = size Ω s t x := Lp.norm_toLp _ _

theorem restrict_dist (hx : Loc Ω x) (hy : Loc Ω y) (hs : 0 ≤ s) (t : ℝ) :
    dist (restrict hx hs t) (restrict hy hs t) = size Ω s t (x-y) := by
  rw [Lp.dist_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae
    ((mem hx hs t).coeFn_toLp.sub (mem hy hs t).coeFn_toLp))

theorem restrict_ae (hx : Loc Ω x) (hs : 0 ≤ s) (t : ℝ) :
    ⇑(restrict hx hs t) =ᵐ[slab Ω s t] Function.uncurry x := (mem hx hs t).coeFn_toLp

private theorem ball {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (F : E → E) {r : ℝ} (hr : 0 < r) (hmap : ∀ z, ‖z‖ ≤ r → ‖F z‖ ≤ r)
    (hd : ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r → dist (F z) (F w) ≤ 1/4 * dist z w) :
    ∃ z, F z = z := by
  let S := Metric.closedBall (0:E) r
  have bound (z : S) : ‖(z : E)‖ ≤ r := mem_closedBall_zero_iff.mp z.property
  let G : S → S := fun z => ⟨F z,mem_closedBall_zero_iff.mpr (hmap _ (bound z))⟩
  have hc : ContractingWith ⟨1/4, by norm_num⟩ G :=
    ⟨show (1:ℝ)/4 < 1 by norm_num,LipschitzWith.of_dist_le_mul fun z w => hd z w (bound z) (bound w)⟩
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self hr.le⟩⟩
  have : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  exact ⟨_,congrArg Subtype.val (hc.fixedPoint_isFixedPt)⟩

/-- A step keeps the entire earlier history. Its length is chosen
after the old solution and its linear response are known. -/
theorem extend (hv : Loc Ω v) (hc : Control Ω v R)
    (hR : ∀ x, Loc Ω x → Loc Ω (R x)) : Extend Ω R := by
  have : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C,hC,hL⟩ := lipschitz hv hc
  obtain ⟨r,hr,hrC⟩ := shrink hC
  intro s hs x hx
  have hRx := hR x hx.1
  obtain ⟨t,hv',hx',hRx',hst⟩ := ((small hv hs hr).and ((small hx.1 hs hr).and
    ((small hRx hs (show 0 < r/2 by positivity)).and
      (show ∀ᶠ t in 𝓝[>] s, s < t from self_mem_nhdsWithin)))).exists
  let F : Y Ω s t → Y Ω s t := fun z => restrict (hR _ (trial_loc hx.1 z)) hs t
  have bound (z : Y Ω s t) (y : Flow) (hy : Loc Ω y) (he : EqTo Ω s x y)
      (hz : ‖z‖ ≤ r) (hy' : size Ω s t y ≤ r) :
      dist (F z) (restrict (hR _ hy) hs t) ≤ 1/4 * size Ω s t (trial x z - y) := by
    unfold F
    rw [restrict_dist]
    have hu := trial_loc hx.1 z
    have h := hL s t hs hst _ _ hu hy ((left x z).trans he)
    have hz' : size Ω s t (trial x z) ≤ r := (trial_size x z).trans_le hz
    exact (size_mono (sub (hR _ hu) (hR _ hy)) hs le_rfl).trans
      (h.trans (mul_le_mul_of_nonneg_right (hrC _ _ _ hv'.le hz' hy') nonneg))
  have hmap (z : Y Ω s t) (hz : ‖z‖ ≤ r) : ‖F z‖ ≤ r := by
    have h := bound z x hx.1 EventuallyEq.rfl hz hx'.le
    rw [← restrict_dist (trial_loc hx.1 z) hx.1 hs t] at h
    have he := dist_le_norm_add_norm (restrict (trial_loc hx.1 z) hs t) (restrict hx.1 hs t)
    rw [restrict_size,restrict_size,trial_size] at he
    have htri := dist_triangle (F z) (restrict hRx hs t) 0
    rw [dist_zero_right,dist_zero_right,restrict_size hRx] at htri
    linarith only [h,he,htri,hRx',hz,hx']
  have hd (z w : Y Ω s t) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
      dist (F z) (F w) ≤ 1/4 * dist z w := by
    rw [← trial_dist x z w]
    exact bound z _ (trial_loc hx.1 w) (left x w).symm hz ((trial_size x w).trans_le hw)
  obtain ⟨z,hz⟩ := ball F hr hmap hd
  have hu := trial_loc hx.1 z
  refine ⟨t,hst,trial x z,hu,join (s := s) ?_ ?_⟩
  · rcases hs.eq_or_lt with h|h
    · subst s; exact origin Ω _ _
    exact (left x z).trans (hx.2.trans (Global.causal hc h hx.1 hu (left x z).symm))
  · refine (right x z).trans ?_
    have he := restrict_ae (hR _ hu) hs t
    change ⇑(F z) =ᵐ[slab Ω s t] _ at he
    rwa [hz] at he

end Finn.Continuation.Local
