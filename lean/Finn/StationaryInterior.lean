-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StationaryInteriorParts
public import Finn.StationaryInteriorSegment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryInterior

/-! Global pressure from the annihilator of compact solenoidal fields.
An increment from a to b is represented by tests with divergence equal
to the difference of the two endpoint bumps at every sufficiently small
scale. Subtraction cancels common endpoints exactly. Thus an increment
around any loop vanishes, with no topological condition on the domain. -/

variable {Ω : Set Plane} {F : Field} {a b c : Plane} {s t : ℝ}

private def Increment (Ω : Set Plane) (F : Field) (a b : Plane) (s : ℝ) : Prop :=
  ∃ v : ℕ → Field,
    (∀ᶠ n in atTop, SmoothTest Ω (v n) ∧
      ∀ x, divV (v n) x = kernel n (a - x) - kernel n (b - x)) ∧
    Tendsto (fun n => ∫ x, inner ℝ (F x) (v n x)) atTop (𝓝 s)

private theorem stationary (a : Plane) : Increment Ω F a a 0 := by
  refine ⟨fun _ => 0, Eventually.of_forall fun n =>
    ⟨⟨contDiff_const, HasCompactSupport.zero, by simp⟩, fun x => ?_⟩, ?_⟩
  · simp [divV, Dx]
  · simp

private theorem difference (ho : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hab : Increment Ω F a b s) (hac : Increment Ω F a c t) :
    Increment Ω F b c (t - s) := by
  obtain ⟨v,hv,hlim⟩ := hab
  obtain ⟨w,hw,hlim'⟩ := hac
  refine ⟨fun n => w n - v n, ?_, (hlim'.sub hlim).congr' ?_⟩
  · filter_upwards [hv, hw] with n hn hm
    refine ⟨⟨hm.1.1.sub hn.1.1, hm.1.2.1.sub hn.1.2.1,
      (tsupport_sub _ _).trans (union_subset hm.1.2.2 hn.1.2.2)⟩, fun x => ?_⟩
    have hd : divV (w n - v n) x = divV (w n) x - divV (v n) x := by
      rw [divV, divV, divV, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Dx, fderiv_sub (hm.1.1.differentiable (by simp) x) (hn.1.1.differentiable (by simp) x)]
      rfl
    rw [hd, hm.2, hn.2]
    ring
  · filter_upwards [hv, hw] with n hn hm
    simp only [Pi.sub_apply, inner_sub_right, integral_sub (int_test ho hF hm.1) (int_test ho hF hn.1)]

private theorem loop_zero
    (h : ∀ v, SmoothTest Ω v → (∀ x, divV v x = 0) → (∫ x, inner ℝ (F x) (v x)) = 0)
    (hs : Increment Ω F a a s) : s = 0 := by
  obtain ⟨v,hv,hlim⟩ := hs
  refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds ?_
  filter_upwards [hv] with n hn
  exact h _ hn.1 (fun x => (hn.2 x).trans (sub_self _))

/-- Choose a common reference point for each class of reachable endpoints.
The only choices left in the primitive are additive constants. -/
private theorem primitive (ho : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (h : ∀ v, SmoothTest Ω v → (∀ x, divV v x = 0) → (∫ x, inner ℝ (F x) (v x)) = 0) :
    ∃ p : Plane → ℝ, ∀ a b s, Increment Ω F a b s → p b - p a = s := by
  classical
  let C (x : Plane) := {y | ∃ r, Increment Ω F x y r}
  have he {x y : Plane} {r : ℝ} (hr : Increment Ω F x y r) : C x ⊆ C y := by
    rintro z ⟨t, ht⟩
    exact ⟨t - r, difference ho hF hr ht⟩
  let base (S : Set Plane) := if hS : S.Nonempty then hS.some else 0
  have hb (x : Plane) : ∃ r, Increment Ω F x (base (C x)) r := by
    have hx : (C x).Nonempty := ⟨x, 0, stationary x⟩
    change base (C x) ∈ C x
    simp only [base, dite_eq_left hx, hx.some_mem]
  choose q hq using hb
  refine ⟨fun x => -q x, fun x y r hr => ?_⟩
  have hc : C x = C y := Subset.antisymm (he hr) (he (difference ho hF hr (stationary x)))
  have hy := difference ho hF hr (hq x)
  rw [hc] at hy
  have hz := loop_zero h (difference ho hF (hq y) hy)
  linarith

private theorem segment_increment {r : ℝ} (hb : b ∈ Metric.ball a r)
    (hs : Metric.closedBall a (r+r) ⊆ Ω) {G : Field} (hG : Continuous G)
    (he : ∀ x ∈ Metric.closedBall a (r+r), G =ᶠ[𝓝 x] F) :
    Increment Ω F a b (curveIntegral (fun x => covector (G x)) (Path.segment a b)) := by
  have hk (n : ℕ) : ContDiff ℝ ∞ (kernel n) := (bump n).contDiff_normed
  have ht := kernel_support (Metric.pos_of_mem_ball hb)
  refine ⟨fun n => transport (kernel n) a b, ?_, (transport_limit hG hb).congr' ?_⟩
  · filter_upwards [ht] with n hn
    exact ⟨transport_test (hk n) hn hb hs, div_transport (hk n) a b⟩
  · filter_upwards [ht] with n hn
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall a (r+r)
    · simp only [(he x hx).eq_of_nhds]
    · have hz : x ∉ tsupport (transport (kernel n) a b) :=
        fun h => hx (transport_support hn hb h)
      simp [image_eq_zero_of_notMem_tsupport hz]

private theorem derivative (ho : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {p : Plane → ℝ} (hp : ∀ a b s, Increment Ω F a b s → p b - p a = s)
    (ha : a ∈ Ω) : HasFDerivAt p (covector (F a)) a := by
  obtain ⟨R,hR,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
  obtain ⟨G,hG,he⟩ := extend_near ho hF (isCompact_closedBall a R) hs
  have heq : G a = F a := (he a (Metric.mem_closedBall_self hR.le)).eq_of_nhds
  rw [← heq]
  have h := HasFDerivAt.curveIntegral_segment_source (a := a) (covector.continuous.comp hG.continuous)
  apply (h.const_add (p a)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds a (half_pos hR)] with b hb
  have hi := segment_increment (F := F) hb (by rwa [add_halves] : Metric.closedBall a
    (R/2 + R/2) ⊆ Ω) hG.continuous (by rwa [add_halves])
  exact sub_eq_iff_eq_add'.mp (hp a b _ hi)

/-- Smooth de Rham pressure lemma on an arbitrary open subset of the plane.
Only integrals against compact tests in the open set are used. -/
theorem deRham (ho : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (h : ∀ v, SmoothTest Ω v → (∀ x, divV v x = 0) → (∫ x, inner ℝ (F x) (v x)) = 0) :
    ∃ p : Plane → ℝ, ContDiffOn ℝ ∞ p Ω ∧ ∀ x ∈ Ω, ∀ i, Dx i p x = F x i := by
  obtain ⟨p,hp⟩ := primitive ho hF h
  have hd (x : Plane) (hx : x ∈ Ω) := derivative ho hF hp hx
  refine ⟨p, ?_, fun x hx i => ?_⟩
  · apply (contDiffOn_infty_iff_fderiv_of_isOpen ho).mpr
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      (covector.contDiff.comp_contDiffOn hF).congr fun x hx => (hd x hx).fderiv⟩
  · rw [Dx, (hd x hx).fderiv, covector_axis]

/-- Recover the pressure and the pointwise divergence equation from an
interior smooth velocity and the two weak identities. -/
theorem pressure {U E : Field} (ho : IsOpen Ω) (hE : Lift E)
    (hu : ContDiffOn ℝ ∞ U Ω) (hs : Solenoidal Ω (U + E)) (hw : SteadyWeak.Equation Ω U) :
    ∃ π : Plane → ℝ, ContDiffOn ℝ ∞ π Ω ∧ ∀ y ∈ Ω, divV U y = 0 ∧
      ∀ i, Dx 0 U y i - lap U y i +
        (∑ j, Dx j (fun z => tensor U U z j) y i) + Dx i π y = 0 := by
  obtain ⟨π,hπ,hg⟩ := deRham ho (smooth_drive ho hu) (fun _ => annihilates ho hu hw)
  refine ⟨π,hπ,fun y hy => ⟨div_of_lift ho hu hE hs y hy, fun i => ?_⟩⟩
  rw [hg y hy]
  simp only [drive, Dirichlet.convection, Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply]
  unfold Dirichlet.column
  ring

/-- In the stationary passage only interior smoothness of the velocity
remains as a regularity input. -/
theorem elliptic {K : Set Plane} {E : Field} (hK : Body K) (hE : Lift E)
    (hr : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ U : Field,
      let Ω := exterior K a
      BoundedContinuous Ω U → Solenoidal Ω (U + E) → SteadyWeak.Equation Ω U →
        ContDiffOn ℝ ∞ U Ω) : SteadyPass.Elliptic K E := by
  intro a ha U Ω hb hs hw
  have hu := hr a ha U hb hs hw
  exact ⟨hu, pressure (Dirichlet.exterior_open hK a) hE hu hs hw⟩

end Finn.StationaryInterior
