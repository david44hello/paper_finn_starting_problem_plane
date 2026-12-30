-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DirichletExterior

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Dirichlet

open Finn.Geometry Vorticity

/-! Application to the exact local norms of Finn.DirichletTests. -/

def Bounds (Ω : Set Plane) (u : Field) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ 2, ∃ d : ℝ, 0 ≤ d ∧
    d^2 ≤ C * (d+1) ∧
    eLpNorm (grad u) 2 (dx (Ω ∩ disk R)) ≤ ENNReal.ofReal (d+C)

variable {K Ω : Set Plane} {u E : Field} {η ψ : Scalar} {B R : ℝ}

theorem disk_meas (r : ℝ) : MeasurableSet (disk r) :=
  (isOpen_lt continuous_radius continuous_const).measurableSet

/-- The possible discrepancy between the regularized field and the given
exterior field is paid for on one fixed bounded region. -/
theorem transfer (hΩ : MeasurableSet Ω) (he : EqOn (streamVelocity ψ) u far)
    (hc : Cut η (R+1) B) :
    eLpNorm (grad u) 2 (dx (Ω ∩ disk R)) ≤
    eLpNorm (grad u) 2 (dx (Ω ∩ disk 3)) +
    eLpNorm (grad (streamVelocity (η^4 * ψ))) 2 volume := by
  let v := streamVelocity (η^4 * ψ)
  let A := (Ω ∩ disk 3).indicator (grad u)
  let G := (disk 3)ᶜ.indicator (grad v)
  have ha : grad u =ᵐ[dx (Ω ∩ disk R)] A + G := by
    filter_upwards [ae_restrict_mem (hΩ.inter (disk_meas R))] with x hx
    by_cases hx3 : x ∈ disk 3
    · simp [A, G, hx.1, hx3]
    have hR : radius x < R := hx.2
    have hr : ¬radius x < 3 := hx3
    have hxu : v =ᶠ[𝓝 x] u :=
      (stream_congr (hc.agree ψ (by change radius x < R+1; linarith))).trans
        (far_agree he (by linarith))
    simp [A, G, hx3, grad_congr hxu]
  rw [eLpNorm_congr_ae ha]
  refine (eLpNorm_restrict_le (A+G) 2 volume _).trans
    ((eLpNorm_add_le (p := 2) (by norm_num)).trans ?_)
  unfold A G
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hΩ.inter (disk_meas 3)).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (disk_meas 3).compl.nullMeasurableSet]
  exact add_le_add le_rfl (eLpNorm_restrict_le _ _ _ _)

/-- The smooth whole-plane representative is only required to agree at
large distances. The local input has no quantifier over growing radii. -/
theorem bounds_of_patch (hΩ : MeasurableSet Ω) (hf : outside ⊆ Ω)
    (hu : SmoothStationary Ω u) (hx : sizeX Ω u < ⊤)
    (hl : MemLp (grad u) 2 (dx (Ω ∩ disk 3)))
    (hψ : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0) (he : EqOn (streamVelocity ψ) u far) :
    Bounds Ω u := by
  obtain ⟨p,hp,hs⟩ := patch_pressure hu hf he
  have h4 := patch_four hx hψ he
  obtain ⟨m,_,hm⟩ := wake_uniform (ψ := ψ)
    (fun _ hy => he (le_of_lt hy)) (smooth_streamVelocity hψ).continuous hx
  have hg := stream_growth (hψ.differentiable (by simp)) hz hm
  obtain ⟨B,hB,hcut⟩ := exists_cut
  let A := |defect ψ p| + 3*B*mass ψ (4*m)
  let N := lpNorm (squareVel ψ) 2 volume
  let Q := Real.sqrt ((4*B)^2 * mass ψ (4*m))
  let L := lpNorm (grad u) 2 (dx (Ω ∩ disk 3))
  let C := A + N*Q + N + Q + L
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) mass_nonneg)
  have hN : 0 ≤ N := lpNorm_nonneg
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hL : 0 ≤ L := lpNorm_nonneg
  refine ⟨C, by unfold C; positivity, fun R hR => ?_⟩
  obtain ⟨η,hc⟩ := hcut (R+1) (by linarith)
  let D := lpNorm (mainTerm η ψ) 2 volume
  have hD : 0 ≤ D := lpNorm_nonneg
  obtain ⟨hd,hv⟩ := hc.energy (by linarith) hB hψ hp hs h4 hg
  change D^2 ≤ A + N*(D+Q) + D*Q at hd
  refine ⟨D,hD,?_,(transfer hΩ he hc).trans ?_⟩
  · have ha : A + N*Q ≤ C := by unfold C; linarith
    have hb : N+Q ≤ C := by unfold C; linarith [mul_nonneg hN hQ]
    linarith only [hd, ha, mul_le_mul_of_nonneg_left hb hD]
  · rw [← ofReal_lpNorm hl]
    refine (add_le_add le_rfl hv).trans ?_
    change ENNReal.ofReal L + ENNReal.ofReal (D+Q) ≤ _
    rw [← ENNReal.ofReal_add hL (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold C
    linarith [mul_nonneg hN hQ]

theorem exterior_open (hK : Body K) (a : ℝ) : IsOpen (exterior K a) :=
  (hK.2.2.1.image (show Continuous (fun x : Plane => a • x) by fun_prop)).isClosed.isOpen_compl

theorem bounds_of_stream (hK : Body K) (hE : Lift E) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hu : SmoothStationary (exterior K a) u) (hx : sizeX (exterior K a) u < ⊤)
    (hl : MemLp (grad u) 2 (dx (exterior K a ∩ disk 3)))
    (hs : Stream (exterior K a) u E) : Bounds (exterior K a) u := by
  obtain ⟨ψ,hψ,hz,he⟩ := hs.patch hu.1 hE (exterior_far hK ha)
  exact bounds_of_patch (exterior_open hK a).measurableSet (exterior_far hK ha)
    hu hx hl hψ hz he

/-- Reduction of Section 5 to local regularity up to the boundary and
existence of a stream for the continuous zero extension. -/
theorem tests_of_stream (hK : Body K) (hE : Lift E)
    (h : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ u, SmoothStationary (exterior K a) u →
      sizeX (exterior K a) u < ⊤ →
      MemLp (grad u) 2 (dx (exterior K a ∩ disk 3)) ∧ Stream (exterior K a) u E) :
    DirichletTests K := by
  intro a ha u hu hx
  obtain ⟨hl,hs⟩ := h a ha u hu hx
  exact bounds_of_stream hK hE ha hu hx hl hs

end Finn.Dirichlet
