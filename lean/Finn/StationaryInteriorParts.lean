-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SteadyPass
public import Finn.DirichletTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryInterior

open Dirichlet Vorticity

/-! Move all derivatives off a compact test. Localize the velocity before
using whole-plane integration by parts, so no boundary values are needed. -/

variable {Ω S : Set Plane} {u v E φ : Field}

theorem extend_near (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hc : IsCompact S) (hs : S ⊆ Ω) :
    ∃ w : Field, ContDiff ℝ ∞ w ∧ ∀ x ∈ S, w =ᶠ[𝓝 x] u := by
  obtain ⟨L,hL,hSL,hLΩ⟩ := exists_compact_between hc ho hs
  obtain ⟨M,hM,hSM,hML⟩ := exists_compact_between hc isOpen_interior hSL
  obtain ⟨χ,hχ,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hM.isClosed hML
  have ht : tsupport χ ⊆ L := by
    rw [tsupport, hsupp]
    exact closure_minimal interior_subset hL.isClosed
  refine ⟨χ • u, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ Ω
    · exact hχ.contDiffAt.smul (hu.contDiffAt (ho.mem_nhds hx))
    apply (contDiffAt_const (c := (0 : Vec))).congr_of_eventuallyEq
    have hz : x ∉ tsupport χ := fun h => hx (hLΩ (ht h))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz]
      with y hy
    simp [show χ y = 0 from hy]
  · filter_upwards [isOpen_interior.mem_nhds (hSM hx)] with y hy
    simp [(hone y).mp (interior_subset hy)]

theorem int_test (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (hφ : SmoothTest Ω φ) :
    Integrable (fun x => inner ℝ (u x) (φ x)) := by
  obtain ⟨w,hw,he⟩ := extend_near ho hu hφ.2.1 hφ.2.2
  refine (int_dot hw.continuous (v := φ) ⟨hφ.1,hφ.2.1,subset_univ _⟩).congr
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · simp only [(he x hx).eq_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem smooth_partial (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (i : Fin 2) :
    ContDiffOn ℝ ∞ (Dx i u) Ω :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hu).2.clm_apply contDiffOn_const

/-- The vector that must equal the pressure gradient. -/
def drive (u : Field) : Field := fun x => lap u x - Dx 0 u x - convection u x

theorem smooth_drive (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (drive u) Ω := by
  have hc (i : Fin 2) : ContDiffOn ℝ ∞ (column u i) Ω :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu).smul hu
  unfold drive lap convection
  simp only [Fin.sum_univ_two]
  exact (((smooth_partial ho (smooth_partial ho hu 0) 0).add
    (smooth_partial ho (smooth_partial ho hu 1) 1)).sub (smooth_partial ho hu 0)).sub
      ((smooth_partial ho (hc 0) 0).add (smooth_partial ho (hc 1) 1))

private theorem parts_laplacian (hu : ContDiff ℝ ∞ u) (hφ : SmoothTest univ φ) :
    (∫ x, inner ℝ (lap u x) (φ x)) = ∫ x, inner ℝ (u x) (lap φ x) := by
  simp only [lap, sum_inner, inner_sum]
  rw [integral_finsetSum _ (fun i _ => int_dot (smooth_Dx (smooth_Dx hu i) i).continuous hφ),
    integral_finsetSum _ (fun i _ => int_dot hu.continuous (test_Dx (test_Dx hφ i) i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [parts_dot (smooth_Dx hu i) hφ, parts_dot hu (test_Dx hφ i), neg_neg]

private theorem whole_parts (hu : ContDiff ℝ ∞ u) (hφ : SmoothTest univ φ) :
    (∫ x, inner ℝ (drive u x) (φ x)) = ∫ x, SteadyWeak.terms u φ x := by
  have ht : SmoothTest univ (lap φ) := by
    unfold lap
    simp only [Fin.sum_univ_two]
    have h (i) := test_Dx (test_Dx hφ i) i
    exact ⟨(h 0).1.add (h 1).1, (h 0).2.1.add (h 1).2.1, subset_univ _⟩
  have hc (i : Fin 2) : ContDiff ℝ ∞ (fun x => tensor u u x i) := smooth_column hu i
  have hl := int_dot (continuous_lap hu) hφ
  have hd := int_dot (smooth_Dx hu 0).continuous hφ
  have h₁ := int_dot hu.continuous (test_Dx hφ 0)
  have h₂ := int_dot hu.continuous ht
  simp only [drive, inner_sub_left, SteadyWeak.terms, inner_add_right]
  rw [integral_sub (hl.sub' hd) (int_dot (continuous_convection hu) hφ), integral_sub hl hd,
    integral_add (h₁.fun_add h₂) (int_pair (F := tensor u u) (fun i => (hc i).continuous) hφ),
    integral_add h₁ h₂, parts_laplacian hu hφ, parts_dot hu hφ]
  unfold convection column
  rw [parts_div (F := tensor u u) hc hφ]
  ring

private theorem drive_congr {x : Plane} (he : v =ᶠ[𝓝 x] u) :
    drive v x = drive u x := by
  have hc (i : Fin 2) : column v i =ᶠ[𝓝 x] column u i := by
    filter_upwards [he] with y hy
    simp [column, tensor, hy]
  simp only [drive, lap, convection, (Dx_congr he 0).eq_of_nhds,
    fun i => (Dx_congr (Dx_congr he i) i).eq_of_nhds,
    fun i => (Dx_congr (hc i) i).eq_of_nhds]

private theorem terms_zero {x : Plane} (hx : x ∉ tsupport φ) :
    SteadyWeak.terms u φ x = 0 := by
  have hi (i : Fin 2) : x ∉ tsupport (Dx i φ) :=
    fun h => hx (tsupport_fderiv_apply_subset ℝ (axis i) h)
  have hd (i : Fin 2) : Dx i φ x = 0 := image_eq_zero_of_notMem_tsupport (hi i)
  have hl : lap φ x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Dx, fderiv_of_notMem_tsupport ℝ (hi i)]
  simp [SteadyWeak.terms, hd, hl, pair, grad]

/-- The smooth momentum residual annihilates every compactly supported
divergence-free test, including tests winding around a hole in Ω. -/
theorem annihilates (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (heq : SteadyWeak.Equation Ω u) (hφ : SmoothTest Ω φ) (hd : ∀ x, divV φ x = 0) :
    (∫ x, inner ℝ (drive u x) (φ x)) = 0 := by
  obtain ⟨w,hw,he⟩ := extend_near ho hu hφ.2.1 hφ.2.2
  have hz := (heq φ hφ hd).2
  rw [dx, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => terms_zero (mt (@hφ.2.2 x) hx))] at hz
  refine Eq.trans ?_ ((whole_parts hw (φ := φ) ⟨hφ.1,hφ.2.1,subset_univ _⟩).trans
    (Eq.trans ?_ hz))
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [drive_congr (he x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp [SteadyWeak.terms, pair, tensor, (he x hx).eq_of_nhds]
    · rw [terms_zero hx, terms_zero hx]

private theorem whole_div (hu : ContDiff ℝ ∞ u) {g : Plane → ℝ} (hg : SmoothTest univ g) :
    (∫ x, g x • divV u x) = -(∫ x, ∑ i, u x i * Dx i g x) := by
  have hc (i : Fin 2) := contDiff_euclidean.mp hu i
  simp only [divV, smul_eq_mul, mul_comm (g _), Finset.sum_mul, Dx_proj hu]
  rw [integral_finsetSum _ (fun i _ => int_mul (smooth_Dx (hc i) i).continuous hg),
    integral_finsetSum _ (fun i _ => int_mul (hc i).continuous (test_Dx hg i))]
  simp_rw [parts_mul (hc _) hg _, Finset.sum_neg_distrib]

theorem classical_div (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (hs : Solenoidal Ω u) :
    ∀ x ∈ Ω, divV u x = 0 := by
  have hc : ContinuousOn (divV u) Ω :=
    continuousOn_finsetSum _ fun i _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (smooth_partial ho hu i).continuousOn
  suffices divV u =ᵐ[volume.restrict Ω] 0 from
    fun _ hx => Measure.eqOn_open_of_ae_eq this ho hc continuous_zero.continuousOn hx
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hc.locallyIntegrableOn ho.measurableSet)
  intro g hg hgk hgs
  obtain ⟨w,hw,he⟩ := extend_near ho hu hgk hgs
  have ht : SmoothTest univ g := ⟨hg,hgk,subset_univ _⟩
  have hz := hs g ht
  rw [dx, setIntegral_eq_integral_of_forall_compl_eq_zero] at hz
  · refine Eq.trans ?_ ((whole_div hw ht).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport g
      · simp only [divV, Dx, (he x hx).fderiv_eq]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · rw [neg_eq_zero]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) hz
      by_cases hx : x ∈ tsupport g
      · simp only [(he x hx).eq_of_nhds]
      · simp [Dx, fderiv_of_notMem_tsupport ℝ hx]
  · intro x hx
    simp [Dx, fderiv_of_notMem_tsupport ℝ (mt (@hgs x) hx)]

theorem div_of_lift (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (hE : Lift E)
    (hs : Solenoidal Ω (u + E)) (x : Plane) (hx : x ∈ Ω) : divV u x = 0 := by
  have hd := classical_div (u := u + E) ho (hu.add hE.1.contDiffOn) hs x hx
  have h : divV (u + E) x = divV u x + divV E x := by
    have hu' := (hu.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    simp only [divV, Dx, fderiv_add hu' (hE.1.differentiable (by simp) x),
      ← Finset.sum_add_distrib]
    rfl
  rwa [h, hE.2.2.2.1 x, add_zero] at hd

end Finn.StationaryInterior
