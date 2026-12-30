-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace Finn.Geometry

/-! Concrete witnesses for the planar starting problem, from the geometry of
the obstacle to the initial velocity. The product norm on `Plane` is different
from the Euclidean radius. The homeomorphism with ℂ keeps the two separate. -/

/-- A closed Euclidean disk in the product coordinates of the paper. -/
def closedDisk (r : ℝ) : Set Plane := {y | radius y ≤ r}

private def toComplex : Plane ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph

private theorem norm_toComplex (y : Plane) : ‖toComplex y‖ = radius y := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [radius, sq]
  rfl

private theorem closedDisk_eq (r : ℝ) :
    closedDisk r = toComplex ⁻¹' closedBall 0 r := by
  ext y
  simp [closedDisk, norm_toComplex]

theorem isCompact_closedDisk (r : ℝ) : IsCompact (closedDisk r) := by
  rw [closedDisk_eq, toComplex.isCompact_preimage]
  exact isCompact_closedBall _ _

theorem frontier_closedDisk (r : ℝ) : frontier (closedDisk r) = {y | radius y = r} := by
  rw [closedDisk_eq, ← toComplex.preimage_frontier, frontier_closedBall']
  ext y
  simp [norm_toComplex]

theorem exterior_closedDisk (r : ℝ) {a : ℝ} (ha : 0 < a) :
    exterior (closedDisk r) a = (closedDisk (a * r))ᶜ := by
  have hrad (y : Plane) : radius (a • y) = a * radius y := by
    rw [← norm_toComplex, ← norm_toComplex]
    change ‖Complex.equivRealProdCLM.symm (a • y)‖ = a * ‖Complex.equivRealProdCLM.symm y‖
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  unfold exterior
  congr 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hrad z).trans_le (mul_le_mul_of_nonneg_left hz ha.le)
  · intro hy
    refine ⟨a⁻¹ • y, ?_, smul_inv_smul₀ ha.ne' y⟩
    have heq := hrad (a⁻¹ • y)
    rw [smul_inv_smul₀ ha.ne'] at heq
    exact (mul_le_mul_iff_right₀ ha).mp (heq.symm.trans_le hy)

theorem isConnected_closedDisk {r : ℝ} (hr : 0 ≤ r) : IsConnected (closedDisk r) := by
  rw [closedDisk_eq, toComplex.isConnected_preimage]
  exact Metric.isConnected_closedBall hr

/-- Polar coordinates exhibit the exterior as the continuous image of a connected product. -/
theorem isConnected_compl_closedDisk {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (closedDisk r)ᶜ := by
  rw [closedDisk_eq, ← preimage_compl, toComplex.isConnected_preimage]
  let f : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have him : f '' (Ioi r ×ˢ sphere (0 : ℂ) 1) = (closedBall 0 r)ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    constructor
    · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hs' : r < s := hs
      have hw' : ‖w‖ = 1 := by simpa using hw
      simpa [f, norm_smul, abs_of_pos (hr.trans_lt hs'), hw'] using hs'
    · intro hz
      have hz' : z ≠ 0 := norm_pos_iff.mp (hr.trans_lt hz)
      refine ⟨(‖z‖, NormedSpace.normalize z), ⟨hz, ?_⟩, NormedSpace.norm_smul_normalize z⟩
      simpa using hz'
  rw [← him]
  exact (isConnected_Ioi.prod (isConnected_sphere (by simp) 0 zero_le_one)).image f
    (continuous_fst.smul continuous_snd).continuousOn

private theorem quadratic_derivative (x v : Plane) :
    fderiv ℝ (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) x v =
      2 * (x.1 * v.1 + x.2 * v.2) := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)
  change fderiv ℝ ((fun y : Plane => y.1 ^ 2) + fun y => y.2 ^ 2) x v = _
  rw [h.fderiv]
  simp [two_smul]
  ring

/-- Every positive radius strictly below one gives a body. The global quadratic
defining function has nonzero derivative in the radial direction on the boundary. -/
theorem body_closedDisk {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : Body (closedDisk r) := by
  have hc := isConnected_closedDisk hr.le
  refine ⟨hc.nonempty, fun _ hy => lt_of_le_of_lt hy hr1, isCompact_closedDisk r, hc,
    isConnected_compl_closedDisk hr.le, ?_⟩
  intro x hx
  rw [frontier_closedDisk] at hx
  have hx' : radius x = r := hx
  have hsq : x.1 ^ 2 + x.2 ^ 2 = r ^ 2 := by
    rw [← hx', radius, Real.sq_sqrt (by positivity)]
  refine ⟨univ, isOpen_univ, mem_univ x, fun y => y.1 ^ 2 + y.2 ^ 2 - r ^ 2,
    by fun_prop, sub_eq_zero.mpr hsq, ?_, ?_⟩
  · intro h
    have hd := congrArg (fun L : Plane →L[ℝ] ℝ => L x) h
    simp [fderiv_sub_const, quadratic_derivative, ← sq, hsq, hr.ne'] at hd
  · intro y _
    simp [closedDisk, radius, Real.sqrt_le_iff, hr.le]

/-- The full disk centered at the origin with radius one half. -/
theorem body_halfDisk : Body (closedDisk (1/2)) :=
  body_closedDisk (by norm_num) (by norm_num)

theorem start_ramp : Start (fun t => max 0 (min t 1)) := by
  refine ⟨by fun_prop, fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl), ?_, ?_⟩
  · exact fun _ ht => max_eq_left ((min_le_left _ _).trans ht)
  · exact fun _ ht => by simp [min_eq_right ht]

theorem datum_zero (Ω : Set Plane) : Datum Ω 0 := by
  refine ⟨MemLp.zero, ?_⟩
  intro φ _
  simp

/-! ### Stream functions and compactly supported data -/

private theorem smooth_Dx {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 2) :
    ContDiff ℝ ∞ (Dx i ψ) :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem Dx_component {u : Field} (hu : ContDiff ℝ ∞ u) (i j : Fin 2) (y : Plane) :
    Dx i u y j = Dx i (fun z => u z j) y := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y
    ((hu.differentiable (by simp)) y).hasFDerivAt
  exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (axis i)) h.fderiv).symm

private theorem Dx_Dx {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i j : Fin 2) (y : Plane) :
    Dx i (Dx j ψ) y = fderiv ℝ (fderiv ℝ ψ) y (axis i) (axis j) := by
  have hd := (hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  unfold Dx
  rw [fderiv_clm_apply (hd y) (differentiableAt_const _)]
  simp

/-- The rotated gradient with the sign convention that the stream function
`y ↦ y.2` gives the horizontal unit velocity. -/
def streamVelocity (ψ : Plane → ℝ) : Field :=
  fun y => !₂[Dx 1 ψ y, -Dx 0 ψ y]

theorem smooth_streamVelocity {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (streamVelocity ψ) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact smooth_Dx hψ 1
  · exact (smooth_Dx hψ 0).neg

theorem tsupport_streamVelocity (ψ : Plane → ℝ) :
    tsupport (streamVelocity ψ) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra h
  apply hy
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, fderiv_of_notMem_tsupport ℝ h]

theorem divV_streamVelocity {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (y : Plane) :
    divV (streamVelocity ψ) y = 0 := by
  have hu := smooth_streamVelocity hψ
  rw [divV, Fin.sum_univ_two, Dx_component hu, Dx_component hu]
  change Dx 0 (Dx 1 ψ) y + Dx 1 (-Dx 0 ψ) y = 0
  have hneg : Dx 1 (-Dx 0 ψ) y = -Dx 1 (Dx 0 ψ) y := by
    simp [Dx, fderiv_neg]
  rw [hneg, Dx_Dx hψ, Dx_Dx hψ,
    (hψ.contDiffAt (x := y)).isSymmSndFDerivAt (by simp) (axis 0) (axis 1), add_neg_cancel]

private theorem integrable_component {u : Field} (hu : ContDiff ℝ ∞ u)
    {φ : Plane → ℝ} (hφ : SmoothTest univ φ) (i : Fin 2) :
    Integrable (fun y => u y i * Dx i φ y) :=
  ((contDiff_euclidean.mp hu i).continuous.mul
    (smooth_Dx hφ.1 i).continuous).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ (axis i)).mul_left

/-- A smooth velocity supported inside the fluid with zero classical divergence
satisfies the whole-plane gradient test. Compact support gives integrability of
both terms in each integration by parts. -/
theorem datum_of_smoothTest {Ω : Set Plane} {u : Field} (hu : SmoothTest Ω u)
    (hdiv : ∀ y, divV u y = 0) : Datum Ω u := by
  refine ⟨(hu.1.continuous.memLp_of_hasCompactSupport (μ := volume) hu.2.1).restrict Ω, ?_⟩
  intro φ hφ
  have hcomp (i : Fin 2) := contDiff_euclidean.mp hu.1 i
  have ha := integrable_component hu.1 hφ
  have hb (i : Fin 2) : Integrable (fun y => Dx i u y i * φ y) := by
    simp_rw [Dx_component hu.1]
    exact ((smooth_Dx (hcomp i) i).continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport
      hφ.2.1.mul_left
  have hparts (i : Fin 2) :
      (∫ y, u y i * Dx i φ y) = -(∫ y, Dx i u y i * φ y) := by
    have hb' := hb i
    simp_rw [Dx_component hu.1] at hb' ⊢
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun y => u y i) (g := φ) (v := axis i) hb' (ha i)
      (((hcomp i).continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
      (fun y _ => (hcomp i).differentiable (by simp) y)
      (fun y _ => hφ.1.differentiable (by simp) y)
  unfold dx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_finsetSum _ (fun i _ => ha i)]
  · simp_rw [hparts]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hb i)]
    unfold divV at hdiv
    simp [← Finset.sum_mul, hdiv]
  · intro y hy
    have hzero : u y = 0 := image_eq_zero_of_notMem_tsupport (mt (@hu.2.2 y) hy)
    simp [hzero]

theorem smoothTest_streamVelocity {Ω : Set Plane} {ψ : Plane → ℝ} (hψ : SmoothTest Ω ψ) :
    SmoothTest Ω (streamVelocity ψ) :=
  ⟨smooth_streamVelocity hψ.1,
    hψ.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_streamVelocity ψ),
    (tsupport_streamVelocity ψ).trans hψ.2.2⟩

theorem datum_streamVelocity {Ω : Set Plane} {ψ : Plane → ℝ} (hψ : SmoothTest Ω ψ) :
    Datum Ω (streamVelocity ψ) :=
  datum_of_smoothTest (smoothTest_streamVelocity hψ) (divV_streamVelocity hψ.1)

/-- Cut off the stream function, preserving incompressibility in the transition region. -/
theorem exists_velocity_eq_e₁ {K Ω : Set Plane} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hsub : K ⊆ Ω) :
    ∃ u : Field, SmoothTest Ω u ∧ (∀ y, divV u y = 0) ∧ ∀ y ∈ K, u y = e₁ := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hsub
  obtain ⟨M, hM, hKM, hML⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ, hχ, _, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hM.isClosed hML
  let ψ : Plane → ℝ := fun y => χ y * y.2
  have hψL : tsupport ψ ⊆ L := by
    refine tsupport_mul_subset_left.trans ?_
    rw [tsupport, hsupp]
    exact closure_minimal interior_subset hL.isClosed
  have hψ : SmoothTest Ω ψ :=
    ⟨hχ.mul contDiff_snd, hL.of_isClosed_subset (isClosed_tsupport _) hψL, hψL.trans hLΩ⟩
  refine ⟨streamVelocity ψ, smoothTest_streamVelocity hψ, divV_streamVelocity hψ.1, ?_⟩
  intro y hy
  have heq : ψ =ᶠ[𝓝 y] Prod.snd := by
    filter_upwards [isOpen_interior.mem_nhds (hKM hy)] with z hz
    simp [ψ, (hone z).mp (interior_subset hz)]
  ext i
  fin_cases i <;> simp [streamVelocity, Dx, heq.fderiv_eq, fderiv_snd, axis, e₁]

/-- The paper's compactly supported divergence-free lift exists. -/
theorem exists_lift : ∃ E : Field, Lift E := by
  have hopen : IsOpen (disk 1) := isOpen_lt (by unfold radius; fun_prop) continuous_const
  have hsub : closedDisk (1/2) ⊆ disk 1 := body_halfDisk.2.1
  obtain ⟨E, hE, hd, h1⟩ := exists_velocity_eq_e₁ (isCompact_closedDisk _) hopen hsub
  exact ⟨E, hE.1, hE.2.1, hE.2.2, hd, fun y hy => h1 y (show radius y ≤ 1/2 from le_of_lt hy)⟩

private theorem eLpNorm_pos_of_ne {Ω : Set Plane} {u : Field} {x : Plane} (hΩ : IsOpen Ω)
    (hu : Continuous u) (hx : x ∈ Ω) (h : u x ≠ 0) : 0 < eLpNorm u 2 (dx Ω) := by
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hae : u =ᵐ[volume.restrict Ω] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp hzero
  exact h (Measure.eqOn_open_of_ae_eq hae hΩ hu.continuousOn continuous_zero.continuousOn hx)

/-- In every nonempty open fluid region there are compactly supported data
with strictly positive finite L² norm, even after restriction to the fluid. -/
theorem exists_nonzero_datum {Ω : Set Plane} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : Field, SmoothTest Ω u ∧ (∀ y, divV u y = 0) ∧ Datum Ω u ∧
      0 < eLpNorm u 2 (dx Ω) ∧ eLpNorm u 2 (dx Ω) < ⊤ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨u, hu, hd, h1⟩ := exists_velocity_eq_e₁ isCompact_singleton hΩ (singleton_subset_iff.mpr hx)
  have hdata := datum_of_smoothTest hu hd
  refine ⟨u, hu, hd, hdata, eLpNorm_pos_of_ne hΩ hu.1.continuous hx ?_, hdata.1.eLpNorm_lt_top⟩
  intro hx0
  rw [h1 x (mem_singleton x)] at hx0
  have h := congrArg (fun v : Vec => v 0) hx0
  simp [e₁] at h

theorem exists_nonzero_exterior_datum {K : Set Plane} (hK : Body K) (a : ℝ) :
    ∃ u : Field, SmoothTest (exterior K a) u ∧ (∀ y, divV u y = 0) ∧ Datum (exterior K a) u ∧
      0 < eLpNorm u 2 (dx (exterior K a)) ∧ eLpNorm u 2 (dx (exterior K a)) < ⊤ := by
  have hcompact := hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)
  exact exists_nonzero_datum hcompact.isClosed.isOpen_compl (nonempty_compl.mpr hcompact.ne_univ)

/-! ### Nonzero tangential boundary values -/

private theorem integral_sublevel_zero {ψ A : Plane → ℝ}
    (hψ : Continuous ψ) (hA : Integrable A)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∫ y, η (ψ y) * A y) = 0) (c : ℝ) :
    (∫ y in {y | ψ y < c}, A y) = 0 := by
  let η (n : ℕ) (t : ℝ) := Real.smoothTransition ((c - t) * n)
  have hη (n : ℕ) : ContDiff ℝ ∞ (η n) := by
    exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞
      (fun t : ℝ => (c - t) * n))
  let Ω := {y | ψ y < c}
  have hΩ : MeasurableSet Ω := (isOpen_lt hψ continuous_const).measurableSet
  rw [← integral_indicator hΩ]
  have ht : Tendsto (fun n => ∫ y, η n (ψ y) * A y) atTop (𝓝 (∫ y, Ω.indicator A y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖A y‖)
      (fun n => (((hη n).continuous.comp hψ).aestronglyMeasurable.mul hA.1)) hA.norm ?_ ?_
    · intro n
      filter_upwards with y
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · filter_upwards with y
      apply tendsto_const_nhds.congr'
      by_cases hy : ψ y < c
      · have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hy)
        filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
        rw [indicator_of_mem (show y ∈ Ω from hy)]
        simp [η, Real.smoothTransition.one_of_one_le hn]
      · filter_upwards with n
        rw [indicator_of_notMem (show y ∉ Ω from hy)]
        have hs : (c - ψ y) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_of_not_gt hy)) (by positivity)
        simp [η, Real.smoothTransition.zero_of_nonpos hs]
  exact tendsto_nhds_unique ht (by simp_rw [fun n => h _ (hη n)]; exact tendsto_const_nhds)

/-- A stream function constant on a level surface produces no flux across it.
Test with smooth functions of the stream function times the original test,
then pass to the strict sublevel indicator by dominated convergence. -/
theorem datum_streamVelocity_sublevel {ψ : Plane → ℝ} (hψ : SmoothTest univ ψ) (c : ℝ) :
    Datum {y | ψ y < c} (streamVelocity ψ) := by
  have hd := datum_streamVelocity hψ
  have hLp := hd.1
  rw [dx, Measure.restrict_univ] at hLp
  refine ⟨hLp.restrict _, ?_⟩
  intro φ hφ
  refine integral_sublevel_zero hψ.1.continuous
    (integrable_finsetSum _ (fun i _ => integrable_component (smooth_streamVelocity hψ.1) hφ i))
    ?_ c
  intro η hη
  have htest : SmoothTest univ ((η ∘ ψ) * φ) :=
    ⟨(hη.comp hψ.1).mul hφ.1, hφ.2.1.mul_left, subset_univ _⟩
  have heq := hd.2 _ htest
  simp only [dx, Measure.restrict_univ] at heq
  refine Eq.trans (integral_congr_ae ?_) heq
  filter_upwards with y
  have hcomp := ((hη.differentiable (by simp)) (ψ y)).hasDerivAt.comp_hasFDerivAt y
    ((hψ.1.differentiable (by simp)) y).hasFDerivAt
  have hmul := (hcomp.mul ((hφ.1.differentiable (by simp)) y).hasFDerivAt).fderiv
  simp [Fin.sum_univ_two, streamVelocity, Dx, hmul]
  ring

/-- A stream function that equals four minus squared radius on the unit disk
and vanishes outside the disk of radius two. -/
def rotationPotential (y : Plane) : ℝ :=
  let t := 4 - (y.1 ^ 2 + y.2 ^ 2)
  t * Real.smoothTransition t

theorem smoothTest_rotationPotential : SmoothTest univ rotationPotential := by
  have hc := isCompact_closedDisk 2
  have hsub : tsupport rotationPotential ⊆ closedDisk 2 := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy
    by_contra hout
    have ht : 4 - (y.1 ^ 2 + y.2 ^ 2) ≤ 0 := by
      norm_num [closedDisk, radius, Real.sqrt_le_iff] at hout
      linarith
    exact hy (by simp [rotationPotential, Real.smoothTransition.zero_of_nonpos ht])
  have ht : ContDiff ℝ ∞ (fun y : Plane => 4 - (y.1 ^ 2 + y.2 ^ 2)) := by fun_prop
  exact ⟨ht.mul (Real.smoothTransition.contDiff.comp ht),
    hc.of_isClosed_subset (isClosed_tsupport _) hsub, subset_univ _⟩

/-- Rigid rotation near the obstacle with a smooth cutoff at large radius. -/
def rotation : Field := streamVelocity rotationPotential

theorem smoothTest_rotation : SmoothTest univ rotation :=
  smoothTest_streamVelocity smoothTest_rotationPotential

theorem divV_rotation (y : Plane) : divV rotation y = 0 :=
  divV_streamVelocity smoothTest_rotationPotential.1 y

theorem rotation_on_unit_disk {y : Plane} (hy : radius y ≤ 1) :
    rotation y = !₂[-2 * y.2, 2 * y.1] := by
  have h : y.1 ^ 2 + y.2 ^ 2 < 3 := by
    have := (Real.sqrt_le_iff.mp hy).2
    linarith
  have heq : rotationPotential =ᶠ[𝓝 y] (fun z : Plane => 4 - (z.1 ^ 2 + z.2 ^ 2)) := by
    have hc : Continuous (fun z : Plane => z.1 ^ 2 + z.2 ^ 2) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with z hz
    have ht : 1 ≤ 4 - (z.1 ^ 2 + z.2 ^ 2) := by
      change z.1 ^ 2 + z.2 ^ 2 < 3 at hz
      linarith
    simp [rotationPotential, Real.smoothTransition.one_of_one_le ht]
  ext i
  fin_cases i <;>
    simp [rotation, streamVelocity, Dx, heq.fderiv_eq, fderiv_const_sub, quadratic_derivative, axis]

theorem rotation_boundary {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {y : Plane}
    (hy : y ∈ frontier (closedDisk r)) :
    y.1 * rotation y 0 + y.2 * rotation y 1 = 0 ∧ rotation y ≠ 0 := by
  rw [frontier_closedDisk, mem_ofPred_eq] at hy
  rw [rotation_on_unit_disk (hy.trans_le hr1)]
  constructor
  · simp
    ring
  · intro h
    have h₀ := congrArg (fun v : Vec => v 0) h
    have h₁ := congrArg (fun v : Vec => v 1) h
    simp at h₀ h₁
    simp [radius, h₀, h₁, hr.ne] at hy

theorem datum_rotation {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Datum (closedDisk r)ᶜ rotation := by
  have hΩ : (closedDisk r)ᶜ = {y | rotationPotential y < 4 - r ^ 2} := by
    ext y
    simp only [mem_compl_iff, closedDisk, mem_ofPred_eq, radius, Real.sqrt_le_iff, hr,
      true_and, not_le, rotationPotential]
    by_cases h : 1 ≤ 4 - (y.1 ^ 2 + y.2 ^ 2)
    · rw [Real.smoothTransition.one_of_one_le h, mul_one, sub_lt_sub_iff_left]
    · have hr2 : r ^ 2 ≤ 1 := by nlinarith
      have hlt : (4 - (y.1 ^ 2 + y.2 ^ 2)) * Real.smoothTransition (4 - (y.1 ^ 2 + y.2 ^ 2))
          ≤ 1 := by
        exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (le_of_not_ge h)).trans
          (Real.smoothTransition.le_one _)
      exact iff_of_true (by linarith) (by linarith)
  rw [hΩ]
  exact datum_streamVelocity_sublevel smoothTest_rotationPotential _

theorem rotation_energy {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    0 < eLpNorm rotation 2 (dx (closedDisk r)ᶜ) ∧
      eLpNorm rotation 2 (dx (closedDisk r)ᶜ) < ⊤ := by
  have hx : ((1, 0) : Plane) ∈ (closedDisk r)ᶜ := by simp [closedDisk, radius, hr1]
  refine ⟨eLpNorm_pos_of_ne (isCompact_closedDisk r).isClosed.isOpen_compl
    smoothTest_rotation.1.continuous hx ?_, (datum_rotation hr hr1.le).1.eLpNorm_lt_top⟩
  rw [rotation_on_unit_disk (by simp [radius])]
  intro h
  have h₁ := congrArg (fun v : Vec => v 1) h
  norm_num at h₁

end Finn.Geometry
