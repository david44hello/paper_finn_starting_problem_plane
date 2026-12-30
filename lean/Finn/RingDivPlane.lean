-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RingDivSupport
public import Finn.RingDivEquation
public import Finn.RingDivEstimate
public import Finn.RingDivFamily

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RingDiv

open Vorticity FarSource
variable {f : Scalar} {q : ℝ≥0∞}

variable {g : Scalar}

private theorem expand (g : Scalar) (x : Plane) (a b : ℝ) :
    fderiv ℝ g x (a,b) = a * Dx 0 g x + b * Dx 1 g x := by
  have he : (a,b) = a • axis 0 + b • axis 1 := by ext <;> simp [axis]
  rw [he, map_add, map_smul, map_smul]
  rfl

private theorem angle_test (hg : SmoothTest univ g) :
    ContDiff ℝ 1 (g ∘ polarCoord.symm) := by
  apply ContDiff.comp (hg.1.of_le (by simp))
  change ContDiff ℝ 1 (fun p : Plane => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
  fun_prop

private theorem derivative (hg : SmoothTest univ g) (p : Plane) (i : Fin 2) :
    Dx i (g ∘ polarCoord.symm) p =
      fderiv ℝ g (polarCoord.symm p) (fderivPolarCoordSymm p (axis i)) := by
  have hd := ((hg.1.differentiable (by simp) _).hasFDerivAt).comp p (hasFDerivAt_polarCoord_symm p)
  rw [Dx, hd.fderiv]
  rfl

theorem tested (hg : SmoothTest univ g) {p : Plane} (hp : p ∈ rect) :
    p.1 * (f (polarCoord.symm p) * g (polarCoord.symm p) +
      ∑ i, solve f (polarCoord.symm p) i * Dx i g (polarCoord.symm p)) =
        load f p * (g ∘ polarCoord.symm) p +
          (radial (load f) p.1 * Dx 0 (g ∘ polarCoord.symm) p +
            angular (load f) p * Dx 1 (g ∘ polarCoord.symm) p) := by
  have hx : polarCoord.symm p ∈ annulus ∩ polarCoord.source :=
    ⟨to_annulus hp,polarCoord.map_target (to_target hp)⟩
  have he : solve f (polarCoord.symm p) = vector (load f) p := by
    rw [solve,indicator_of_mem hx,polarCoord.right_inv (to_target hp)]
  have h0 : fderivPolarCoordSymm p (axis 0) = (Real.cos p.2,Real.sin p.2) := by
    unfold fderivPolarCoordSymm
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    simp [axis]
  have h1 : fderivPolarCoordSymm p (axis 1) = (-p.1 * Real.sin p.2,p.1 * Real.cos p.2) := by
    unfold fderivPolarCoordSymm
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    simp [axis]
  rw [he,derivative hg,derivative hg,h0,h1,expand,expand]
  have hpos := zero_lt_one.trans hp.1.1
  change p.1 * _ = p.1 * f (polarCoord.symm p) * g (polarCoord.symm p) + _
  simp [vector,Fin.sum_univ_two]
  field_simp
  ring

/-- The divergence equation holds against all compact smooth tests in
the plane, even when the tests meet the annular boundary. -/
theorem equation (hs : tsupport f ⊆ annulus) (hz : ZeroIntegral f) :
    DivPrimitive f (solve f) := by
  have hm := memLp_one_iff_integrable.mpr hz.1
  have hf := memLp_one_iff_integrable.mp (load_mem one_pos hm)
  have hv := ((estimate one_pos (rectangleEstimate le_rfl (by finiteness))).choose_spec.2 f hm).1
  intro g hg
  constructor
  · refine (hz.1.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hg.1.continuous hg.2.1).add ?_
    exact integrable_finsetSum _ fun i _ =>
      ((hv.eval_piLp i).locallyIntegrable le_rfl).integrable_smul_right_of_hasCompactSupport
        (smooth_Dx hg.1 i).continuous (hg.2.1.fderiv_apply ℝ (axis i))
  · have he := rectangleFormula (load f) hf ((load_integral hs).trans hz.2) _
      (angle_test hg)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := annulus)]
    · exact (integrate _).trans ((integral_congr_ae
        (good_point.mono fun _ hp => tested hg hp)).trans he.2)
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport f from fun h => hy (hs h)),
        solve,hy]

/-- A concrete annular right inverse in each finite Lᵖ space, including
a single choice acting on arbitrary jointly measurable families. -/
theorem solver (hq : 1 ≤ q) (ht : q < ⊤) :
    ∃ b : Bogovskii q, b.Families := by
  obtain ⟨A,hA,h⟩ := estimate (zero_lt_one.trans_le hq) (rectangleEstimate hq ht)
  exact ⟨⟨solve,A,hA,fun f hs hz hf => ⟨equation hs hz,support hs hz,h f hf⟩⟩,
    fun I hI g hg _ => joint_solve I hI g hg⟩

end Finn.RingDiv
