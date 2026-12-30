-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DirichletEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.Dirichlet

open Finn.Geometry Vorticity

/-! Matching the whole-plane calculation to the stationary solution.
We alter the stream and pressure once in a fixed interior disk. No
integration by parts across the obstacle is used in the energy test. -/

variable {K Ω : Set Plane} {a : ℝ} {u v E : Field} {ψ ζ p q : Scalar} {x : Plane}

/-- A differentiable primitive of the continuous zero extension, with
the sign convention from Finn.Geometry. -/
def Stream (Ω : Set Plane) (u E : Field) : Prop :=
  ∃ ψ : Scalar, Differentiable ℝ ψ ∧ streamVelocity ψ = Ω.indicator (u + E)

theorem body_small (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4)) :
    (exterior K a)ᶜ ⊆ disk (1/2) := by
  rw [exterior, compl_compl]
  rintro _ ⟨x,hx,rfl⟩
  have hr : radius (a • x) = a * radius x := by
    change Real.sqrt ((a * x.1) ^ 2 + (a * x.2) ^ 2) = a * radius x
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.1.le]
    rfl
  have hx' : radius x < 1 := hK.2.1 hx
  change radius _ < _
  rw [hr]
  exact lt_of_le_of_lt ((mul_le_of_le_one_right ha.1.le hx'.le).trans ha.2) (by norm_num)

theorem exterior_far (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4)) :
    outside ⊆ exterior K a := by
  intro x hx
  by_contra h
  have hs : radius x < 1/2 := body_small hK ha h
  exact (show 1 < radius x from hx).not_ge (by linarith)

theorem outside_open : IsOpen outside := isOpen_lt continuous_const continuous_radius

def form : Vec →L[ℝ] Plane →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem form_apply (w : Vec) (z : Plane) : form w z = w 0 * z.2 - w 1 * z.1 := rfl

theorem derivative_stream (f : Scalar) (x : Plane) :
    fderiv ℝ f x = form (streamVelocity f x) := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z.1 • axis 0 + z.2 • axis 1 := by ext <;> simp [axis]
  conv => lhs; arg 2; rw [hz]
  simp [map_add, map_smul, form_apply, streamVelocity, Dx]
  ring

theorem smooth_exterior (hu : ContDiffOn ℝ ∞ u Ω) (hf : outside ⊆ Ω)
    (hd : Differentiable ℝ ψ) (he : EqOn (streamVelocity ψ) u outside) :
    ContDiffOn ℝ ∞ ψ outside := by
  apply (contDiffOn_infty_iff_fderiv_of_isOpen outside_open).mpr
  refine ⟨hd.differentiableOn, (form.contDiff.comp_contDiffOn (hu.mono hf)).congr ?_⟩
  intro y hy
  rw [derivative_stream, he hy]
  rfl

theorem smooth_cut (hz : Mask ζ) (hp : ContDiffOn ℝ ∞ p outside) :
    ContDiff ℝ ∞ (ζ * p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 1 < radius x
  · exact hz.smooth.contDiffAt.mul (hp.contDiffAt (outside_open.mem_nhds hx))
  have hx' : radius x < 9/8 := by linarith
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hx')] with y hy
  simp [hz.inner y (le_of_lt hy)]

theorem outer_cut (hz : Mask ζ) (p : Scalar) (hx : 11/8 < radius x) :
    ζ * p =ᶠ[𝓝 x] p := by
  filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  simp [hz.outer y (le_of_lt hy)]

/-- The weak stream data need no growth or second derivative bound.
After cutting away the obstacle the stream is smooth everywhere. -/
theorem Stream.patch (hs : Stream Ω u E) (hu : ContDiffOn ℝ ∞ u Ω)
    (hE : Lift E) (hf : outside ⊆ Ω) :
    ∃ ψ : Scalar, ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ EqOn (streamVelocity ψ) u far := by
  obtain ⟨f,hd,he⟩ := hs
  have hout : EqOn (streamVelocity f) u outside := by
    intro y hy
    have hy' : y ∉ tsupport E := fun h => (show 1 < radius y from hy).not_ge
      (le_of_lt (hE.2.2.1 h))
    rw [he, indicator_of_mem (hf hy), Pi.add_apply, image_eq_zero_of_notMem_tsupport hy', add_zero]
  obtain ⟨ζ,hz⟩ := exists_mask
  refine ⟨ζ * f, smooth_cut hz (smooth_exterior hu hf hd hout), ?_, fun y hy => ?_⟩
  · simp [hz.inner 0 (by norm_num [radius])]
  · have hy' : 2 ≤ radius y := hy
    rw [(stream_congr (outer_cut hz f (by linarith : 11/8 < radius y))).eq_of_nhds]
    exact hout (by change 1 < radius y; linarith)

theorem Dx_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Plane → F}
    (he : f =ᶠ[𝓝 x] g) (i : Fin 2) : Dx i f =ᶠ[𝓝 x] Dx i g := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  change f =ᶠ[𝓝 y] g at hy
  simp [Dx, hy.fderiv_eq]

theorem grad_congr (he : u =ᶠ[𝓝 x] v) : grad u x = grad v x :=
  funext fun i => (Dx_congr he i).eq_of_nhds

theorem residual_congr (he : u =ᶠ[𝓝 x] v) (hp : p =ᶠ[𝓝 x] q) :
    residual u p x = residual v q x := by
  have hc (i : Fin 2) : column u i =ᶠ[𝓝 x] column v i := by
    filter_upwards [he] with y hy
    simp [column, tensor, hy]
  simp only [residual, lap, pressureGrad, convection, (Dx_congr he 0).eq_of_nhds,
    fun i => (Dx_congr (Dx_congr he i) i).eq_of_nhds,
    fun i => (Dx_congr (hc i) i).eq_of_nhds, fun i => (Dx_congr hp i).eq_of_nhds]

theorem far_agree (he : EqOn u v far) (hx : 2 < radius x) : u =ᶠ[𝓝 x] v :=
  (continuous_radius.continuousAt.eventually (le_mem_nhds hx)).mono fun _ hy => he hy

theorem patch_pressure (hu : SmoothStationary Ω u) (hf : outside ⊆ Ω)
    (he : EqOn (streamVelocity ψ) u far) : ∃ q, ContDiff ℝ ∞ q ∧ Supported ψ q := by
  obtain ⟨p,hp,h⟩ := hu.2.2.2.2
  obtain ⟨ζ,hz⟩ := exists_mask
  refine ⟨ζ * p, smooth_cut hz (hp.mono hf), fun x hx => ?_⟩
  rw [residual_congr (far_agree he hx) (outer_cut hz p (by linarith))]
  have hr := (h x (hf (by change 1 < radius x; linarith))).2
  ext i
  have hi := hr i
  change Dx 0 u x i - lap u x i + (∑ j, Dx j (column u j) x i) + Dx i p x = 0 at hi
  fin_cases i <;> simpa [residual, convection, pressureGrad, Fin.sum_univ_two] using hi

theorem patch_four (hx : sizeX Ω u < ⊤) (hψ : ContDiff ℝ ∞ ψ)
    (he : EqOn (streamVelocity ψ) u far) : MemLp (streamVelocity ψ) 4 volume := by
  have hw := (smooth_streamVelocity hψ).continuous
  have hm : MemLp (fun y => ‖streamVelocity ψ y‖) 6 (dx (near univ)) := by
    have : IsFiniteMeasure (dx (near univ)) := by
      constructor
      rw [dx, Measure.restrict_apply_univ]
      exact (measure_mono (show near univ ⊆ disk 2 from inter_subset_right)).trans_lt
        ((Compact.volume_disk_le _).trans_lt (by finiteness))
    obtain ⟨C,hC⟩ := (isCompact_closedDisk 2).exists_bound_of_continuousOn hw.norm.continuousOn
    apply MemLp.of_bound hw.norm.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (show MeasurableSet (near univ) by
      rw [near, univ_inter]; exact (isOpen_lt continuous_radius continuous_const).measurableSet)] with y hy
    exact hC y (show radius y ≤ 2 from le_of_lt hy.2)
  have hfar : (fun y => wake y * ‖streamVelocity ψ y‖) =ᵐ[dx far]
      (fun y => wake y * ‖u y‖) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet far from
      (isClosed_le continuous_const continuous_radius).measurableSet)] with y hy
    rw [he hy]
  have hs : sizeX univ (streamVelocity ψ) < ⊤ := by
    unfold sizeX xSlice
    unfold dx at hfar
    dsimp only
    rw [eLpNorm_congr_ae hfar]
    exact ENNReal.add_lt_top.mpr ⟨hm.eLpNorm_lt_top, le_add_self.trans_lt hx⟩
  have hh := (Smoothing.four_le_sizeX (Ω := univ) hw.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hs)
  rw [dx, Measure.restrict_univ] at hh
  exact (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr hh

end Finn.Dirichlet
