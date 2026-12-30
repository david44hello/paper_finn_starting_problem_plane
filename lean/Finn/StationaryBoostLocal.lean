-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StationaryBoostBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryBoost.Interior

/-! Compact localization of continuous velocity and stress. The cut fields
are used in the Stokes identities only on the smaller ball where they
agree exactly with the given fields. -/

variable {Ω S : Set Plane} {U V : Field} {F G : Force} {a : Plane}

private theorem localize (h : Stokes Ω U F) (hs : S ⊆ Ω)
    (hv : EqOn V U S) (hg : EqOn G F S) : Stokes S V G := by
  refine ⟨(h.velocity.mono hs).congr hv, fun j =>
    ((h.stress j).mono hs).congr fun x hx => congrFun (hg hx) j,?_,?_⟩
  · intro g ht
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (h.free g ⟨ht.1,ht.2.1,ht.2.2.trans hs⟩)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [hv hx]
    · simp [Dx, fderiv_of_notMem_tsupport ℝ (mt (@ht.2.2 x) hx)]
  · intro φ ht hd
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (h.momentum φ ⟨ht.1,ht.2.1,ht.2.2.trans hs⟩ hd)
    refine congrArg₂ (· + ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
      (integral_congr_ae (ae_of_all _ fun x => ?_))
    · by_cases hx : x ∈ S
      · simp only [hv hx]
      · have hz : x ∉ tsupport (Dx j φ) := fun hh => hx ((testDx ht j).2.2 hh)
        simp [Dx, fderiv_of_notMem_tsupport ℝ hz]
    · by_cases hx : x ∈ S
      · simp only [hg hx]
      · simp [Dx, fderiv_of_notMem_tsupport ℝ (mt (@ht.2.2 x) hx)]

structure Patch (S : Set Plane) (a : Plane) (U : Field) (F : Force) where
  r : ℝ
  pos : 0 < r
  sub : Metric.closedBall a (r+r) ⊆ S
  v : Field
  g : Force
  velocity : Continuous v
  stress : ∀ j, Continuous (fun x => g x j)
  compact : HasCompactSupport v
  compact_stress : ∀ j, HasCompactSupport (fun x => g x j)
  agree : EqOn v U (Metric.closedBall a (r+r))
  agree_stress : EqOn g F (Metric.closedBall a (r+r))
  stokes : Stokes (Metric.closedBall a (r+r)) v g

theorem patch (ho : IsOpen Ω) (h : Stokes Ω U F) (hs : S ∈ 𝓝 a) (hS : S ⊆ Ω) :
    Nonempty (Patch S a U F) := by
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let r := R/4
  have hr : 0 < r := by unfold r; positivity
  have hr' : r+r < R := by unfold r; linarith
  let b : ContDiffBump a := ⟨r+r,R,by positivity,hr'⟩
  have ht : tsupport (⇑b) ⊆ Ω := b.tsupport_eq.subset.trans (hb.trans hS)
  have he (V : Field) : EqOn (⇑b • V) V (Metric.closedBall a (r+r)) := by
    intro x hx
    simp [b.one_of_mem_closedBall hx]
  have hc {V : Field} (hv : ContinuousOn V Ω) : Continuous (⇑b • V) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact b.continuous.continuousAt.smul (hv.continuousAt (ho.mem_nhds hx))
    apply (continuousAt_const (y := (0:Vec))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx)] with y hy
    simp [show b y = 0 from hy]
  have hs' := (Metric.closedBall_subset_closedBall hr'.le).trans hb
  have hg : EqOn (⇑b • F) F (Metric.closedBall a (r+r)) :=
    fun x hx => funext fun j => he (fun z => F z j) hx
  exact ⟨⟨r,hr,hs',⇑b • U,⇑b • F,hc h.velocity,fun j => hc (h.stress j),
    b.hasCompactSupport.smul_right,fun _ => b.hasCompactSupport.smul_right,
    he U,hg,localize h (hs'.trans hS) (he U) hg⟩⟩

namespace Patch

variable (d : Patch S a U F) {i : Fin 2} (P : Profile i)

def component (x : Plane) : ℝ :=
  (sample d.v P.m x ((Real.sqrt d.r)^2) -
    ∑ j, potential (fun y => d.g y j) (Dx j P.v) (Real.sqrt d.r) x) / P.mass

theorem inside {x : Plane} (hx : x ∈ Metric.ball a d.r) :
    Metric.closedBall x ((Real.sqrt d.r)^2) ⊆ Metric.closedBall a (d.r+d.r) := by
  rw [Real.sq_sqrt d.pos.le]
  exact fun y hy => Metric.mem_closedBall.mpr ((dist_triangle y x a).trans
    (add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_ball.mp hx).le))

theorem subset : Metric.ball a d.r ⊆ Metric.closedBall a (d.r+d.r) :=
  Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
    (le_add_of_nonneg_right d.pos.le))

theorem component_eq : EqOn (fun x => U x i) (d.component P) (Metric.ball a d.r) := by
  intro x hx
  have he := formula d.stokes P d.velocity d.compact d.stress (Real.sqrt_pos.mpr d.pos) (d.inside hx)
  rw [d.agree (d.subset hx)] at he
  rw [component, ← he, mul_comm, mul_div_cancel_right₀ _ P.pos.ne']

theorem component_half : Half (d.component P) := by
  have hp := Real.sqrt_pos.mpr d.pos
  obtain ⟨C,hC,hc⟩ := sample_half d.velocity d.compact P.test hp
  have hh (j) := potential_half (d.stress j) (d.compact_stress j) (testDx P.sol j) hp
  obtain ⟨D,hD,hd⟩ := hh 0
  obtain ⟨E,hE,he⟩ := hh 1
  refine ⟨(C+(D+E))/P.mass, div_nonneg (by positivity) P.pos.le, fun x y => ?_⟩
  simp only [component, Fin.sum_univ_two, ← sub_div, norm_div, Real.norm_of_nonneg P.pos.le]
  rw [sub_sub_sub_comm, add_sub_add_comm, div_mul_eq_mul_div, add_mul, add_mul]
  apply div_le_div_of_nonneg_right _ P.pos.le
  exact (norm_sub_le _ _).trans (add_le_add (hc x y)
    ((norm_add_le _ _).trans (add_le_add (hd x y) (he x y))))

theorem component_one (h : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S,
    ‖F x j - F y j‖ ≤ C * Real.sqrt (dist x y)) :
    ContDiffOn ℝ 1 (d.component P) (Metric.ball a d.r) := by
  have hh (j) : ContDiffOn ℝ 1
      (potential (fun y => d.g y j) (Dx j P.v) (Real.sqrt d.r)) (Metric.ball a d.r) := by
    obtain ⟨C,hC,hf⟩ := h j
    refine potential_one Metric.isOpen_ball (d.stress j) (d.compact_stress j) (testDx P.sol j)
      hC (fun x hx t ht z hz => ?_)
    have hdist : dist (x + t^2 • z) x ≤ t^2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      rw [unitDisk, Metric.mem_closedBall, dist_zero_right] at hz
      exact mul_le_of_le_one_right (sq_nonneg _) hz
    have hy := d.inside hx (Metric.mem_closedBall.mpr
      (hdist.trans (pow_le_pow_left₀ ht.1.le ht.2 2)))
    rw [d.agree_stress hy, d.agree_stress (d.subset hx)]
    exact (hf _ (d.sub hy) _ (d.sub (d.subset hx))).trans
      (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hdist).trans_eq
        (Real.sqrt_sq ht.1.le)) hC)
  have hs := sample_one d.velocity d.compact P.test (pow_pos (Real.sqrt_pos.mpr d.pos) 2)
  unfold component
  simp only [Fin.sum_univ_two]
  exact (hs.contDiffOn.sub ((hh 0).add (hh 1))).div_const _

end Patch

theorem half (ho : IsOpen Ω) (h : Stokes Ω U F) : LocalHalf Ω U := by
  intro a ha
  obtain ⟨d⟩ := patch ho h (ho.mem_nhds ha) (Subset.refl _)
  obtain ⟨p⟩ := profile 0
  obtain ⟨q⟩ := profile 1
  obtain ⟨C,hC,hp⟩ := d.component_half p
  obtain ⟨D,hD,hq⟩ := d.component_half q
  obtain ⟨B,hB⟩ := d.compact.exists_bound_of_continuous d.velocity
  have hb := (norm_nonneg _).trans (hB a)
  refine ⟨Metric.ball a d.r,Metric.ball_mem_nhds a d.pos,d.subset.trans d.sub,
    B+(C+D),by positivity,fun x hx => ⟨?_,fun y hy => ?_⟩⟩
  · rw [← d.agree (d.subset hx)]
    exact (hB x).trans (le_add_of_nonneg_right (by positivity))
  have hv (w : Vec) : ‖w‖ ≤ ‖w 0‖ + ‖w 1‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [mul_nonneg (norm_nonneg (w 0)) (norm_nonneg (w 1))]⟩
  refine (hv _).trans ?_
  simp only [PiLp.sub_apply, d.component_eq p hx, d.component_eq q hx,
    d.component_eq p hy, d.component_eq q hy]
  exact (add_le_add (hp x y) (hq x y)).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb) (Real.sqrt_nonneg _))

theorem one (ho : IsOpen Ω) (h : Stokes Ω U F) (hf : ∀ j, LocalHalf Ω (fun x => F x j)) :
    ContDiffOn ℝ 1 U Ω := by
  intro a ha
  obtain ⟨S,hS,hs,C,hC,hc⟩ := hf 0 a ha
  obtain ⟨T,hT,_,D,hD,hd⟩ := hf 1 a ha
  obtain ⟨d⟩ := patch ho h (inter_mem hS hT) (inter_subset_left.trans hs)
  have hloc : ContDiffOn ℝ 1 U (Metric.ball a d.r) := by
    apply contDiffOn_euclidean.mpr
    intro i
    obtain ⟨p⟩ := profile i
    refine (d.component_one p ?_).congr (d.component_eq p)
    intro j
    fin_cases j
    · exact ⟨C,hC,fun x hx y hy => (hc x hx.1).2 y hy.1⟩
    · exact ⟨D,hD,fun x hx y hy => (hd x hx.2).2 y hy.2⟩
  exact (hloc.contDiffAt (Metric.ball_mem_nhds _ d.pos)).contDiffWithinAt

end Finn.StationaryBoost.Interior

namespace Finn.StationaryBoost

/-- The two linear estimates follow from the compact test formula on
each interior ball. No boundary regularity or pressure is required. -/
theorem linearRegularity : LinearRegularity := by
  intro Ω ho U F h
  exact ⟨Interior.half ho h, Interior.one ho h⟩

end Finn.StationaryBoost
