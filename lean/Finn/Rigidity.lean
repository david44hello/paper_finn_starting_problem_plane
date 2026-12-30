-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Entire
public import Finn.Far

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Finn.Rigidity

/-! ## Section 5. Uniqueness of small entire solutions -/

/-- The two Euclidean columns form an orthogonal direct sum. -/
theorem matrixSize_eq_norm (A : Tensor) :
    matrixSize A = ‖(WithLp.toLp 2 A : PiLp 2 (fun _ : Fin 2 => Vec))‖ :=
  (PiLp.norm_eq_of_L2 _).symm

theorem matrixSize_add_le (A B : Tensor) :
    matrixSize (A + B) ≤ matrixSize A + matrixSize B := by
  simp only [matrixSize_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

/-- Expand the difference in the two slots before taking the Euclidean norm. -/
theorem tensor_difference_le (u v : Field) (y : Plane) :
    matrixSize (tensor u u y - tensor v v y) ≤ (‖u y‖ + ‖v y‖) * ‖(u - v) y‖ := by
  have h : tensor u u y - tensor v v y = tensor u (u - v) y + tensor (u - v) v y := by
    funext i
    simp only [tensor, Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, sub_smul, smul_sub,
      sub_add_sub_cancel]
  rw [h]
  refine (matrixSize_add_le _ _).trans_eq ?_
  rw [matrixSize_tensor, matrixSize_tensor, add_mul, mul_comm ‖(u - v) y‖]

private theorem measurable_difference {u v : Field}
    (hu : AEStronglyMeasurable u volume) (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (fun y => matrixSize (tensor u u y - tensor v v y)) volume := by
  have hc : Continuous (fun p : Vec × Vec =>
      matrixSize ((fun i : Fin 2 => p.1 i • p.1) - (fun i => p.2 i • p.2))) := by
    simp only [matrixSize, Pi.sub_apply]
    fun_prop
  have hm := hc.comp_aestronglyMeasurable (hu.prodMk hv)
  exact hm

/-- The same estimate for the signed forcing in the difference equation. -/
theorem sizeZ_difference_le (Ω : Set Plane) {u v : Field}
    (hu : AEStronglyMeasurable u volume) (hv : AEStronglyMeasurable v volume) :
    sizeZ Ω (-tensor u u - -tensor v v) ≤
      (sizeX Ω u + sizeX Ω v) * sizeX Ω (u - v) := by
  have hsign : -tensor u u - -tensor v v = -(tensor u u - tensor v v) := by abel
  rw [hsign]
  have hneg (F : Force) : sizeZ Ω (-F) = sizeZ Ω F := by simp [sizeZ, matrixSize]
  rw [hneg, sizeZ]
  simp only [Pi.sub_apply]
  refine zSlice_le_of_le_add_mul Ω (fun y => ‖u y‖) (fun y => ‖v y‖)
    (fun y => ‖(u - v) y‖) (measurable_difference hu hv) (Eventually.of_forall fun y => ?_)
  have hn : 0 ≤ matrixSize (tensor u u y - tensor v v y) := Real.sqrt_nonneg _
  rw [abs_of_nonneg hn]
  exact tensor_difference_le u v y

theorem sizeX_le_flowSize (Ω : Set Plane) (u : Flow) (t : ℝ) :
    sizeX Ω (u t) ≤ flowSize Ω u :=
  le_iSup (fun s => sizeX Ω (u s)) t

theorem difference_Z_le (K : Set Plane) (a : ℝ) {u v : Flow}
    (hu : ∀ t, AEStronglyMeasurable (u t) volume)
    (hv : ∀ t, AEStronglyMeasurable (v t) volume) :
    (whole a unitDrive (u - v) (negativeProduct u u - negativeProduct v v) 0).Z K ≤
      (flowSize (exterior K a) u + flowSize (exterior K a) v) *
        flowSize (exterior K a) (u - v) := by
  refine iSup₂_le fun t _ => (sizeZ_difference_le (exterior K a) (hu t) (hv t)).trans ?_
  exact mul_le_mul' (add_le_add (sizeX_le_flowSize _ u t) (sizeX_le_flowSize _ v t))
    (sizeX_le_flowSize _ (u - v) t)

variable {K : Set Plane} {T : Evolution} {E : Field} {a C e : ℝ}

theorem near_union_far (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4)) :
    near (exterior K a) ∪ far = exterior K a := by
  refine Subset.antisymm (union_subset inter_subset_left (Far.far_subset_exterior hK ha)) ?_
  intro y hy
  rcases lt_or_ge (radius y) 2 with h | h
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr h

/-- The near L⁶ term and the weighted essential supremum together
detect equality up to spatial null sets, including the circle of radius two. -/
theorem ae_zero_of_sizeX_eq_zero (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    {w : Field} (hw : sizeX (exterior K a) w = 0) : w =ᵐ[dx (exterior K a)] 0 := by
  unfold sizeX xSlice at hw
  obtain ⟨hn, hf⟩ := add_eq_zero.mp hw
  have hn' := (eLpNorm_eq_zero_iff (by norm_num : (6 : ℝ≥0∞) ≠ 0)).mp hn
  have hf' := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp hf
  change ∀ᵐ y ∂volume.restrict (exterior K a), w y = 0
  rw [← near_union_far hK ha, ae_restrict_union_iff]
  constructor
  · filter_upwards [hn'] with y hy
    exact norm_eq_zero.mp hy
  · have hm : MeasurableSet far := measurableSet_le measurable_const (by unfold radius; fun_prop)
    filter_upwards [hf', ae_restrict_mem hm] with y hy hfar
    have hpos : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hfar)
    exact norm_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hpos.ne')

/-- The difference solves the homogeneous boundary problem. Its Z norm is
finite by the solution property, so the linear estimate gives a finite X norm
before we cancel it in the strict contraction inequality. -/
theorem flowSize_sub_eq_zero (hC : 0 < C) (he : 0 ≤ e) (hsmall : 4 * C * e < 1)
    (hb : LinearBound K T E a C e) (hdiff : DifferenceLaw K T E)
    {u v : Flow} (hu : Entire K T E a u) (hv : Entire K T E a v)
    (hXu : flowSize (exterior K a) u ≤ ENNReal.ofReal (2*e))
    (hXv : flowSize (exterior K a) v ≤ ENNReal.ofReal (2*e)) :
    flowSize (exterior K a) (u - v) = 0 := by
  have hP := hdiff a u v hu hv
  have hX := (hb _ hP rfl).1
  rw [whole_X] at hX
  simp only [whole, ENNReal.ofReal_zero, add_zero] at hX
  have hfin := hX.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hP.2.2.2.2.2.2.2.1)
  have hZ := difference_Z_le K a hu.2 hv.2
  have hcontract : ENNReal.ofReal C *
      (flowSize (exterior K a) u + flowSize (exterior K a) v) < 1 := by
    refine (mul_le_mul_right (add_le_add hXu hXv) _).trans_lt ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_lt_one]
    linarith only [hsmall]
  by_contra hne
  have hlt := ENNReal.mul_lt_mul_left hne hfin.ne hcontract
  rw [one_mul, mul_assoc] at hlt
  exact (hX.trans (mul_le_mul_right hZ _)).not_gt hlt

/-- Any two entire solutions in the ball of radius 2e agree at each time. -/
theorem unique (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hC : 0 < C) (he : 0 ≤ e) (hsmall : 4 * C * e < 1)
    (hb : LinearBound K T E a C e) (hdiff : DifferenceLaw K T E)
    {u v : Flow} (hu : Entire K T E a u) (hv : Entire K T E a v)
    (hXu : flowSize (exterior K a) u ≤ ENNReal.ofReal (2*e))
    (hXv : flowSize (exterior K a) v ≤ ENNReal.ofReal (2*e)) :
    ∀ t : ℝ, u t =ᵐ[dx (exterior K a)] v t := by
  have hd := flowSize_sub_eq_zero hC he hsmall hb hdiff hu hv hXu hXv
  intro t
  have ht := (sizeX_le_flowSize (exterior K a) (u - v) t).trans_eq hd
  filter_upwards [ae_zero_of_sizeX_eq_zero hK ha (nonpos_iff_eq_zero.mp ht)] with y hy
  exact sub_eq_zero.mp hy

/-- Compare a small entire solution with each of its time translates. -/
theorem stationary (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hC : 0 < C) (he : 0 ≤ e) (hsmall : 4 * C * e < 1)
    (hb : LinearBound K T E a C e) (hdiff : DifferenceLaw K T E)
    (htr : TranslationLaw K T E) {u : Flow} (hu : Entire K T E a u)
    (hXu : flowSize (exterior K a) u ≤ ENNReal.ofReal (2*e)) :
    ∀ t : ℝ, u t =ᵐ[dx (exterior K a)] u 0 := by
  intro t
  have hXt : flowSize (exterior K a) (fun s => u (s + t)) ≤ ENNReal.ofReal (2*e) :=
    iSup_le fun s => (sizeX_le_flowSize _ u (s + t)).trans hXu
  simpa only [zero_add] using
    unique hK ha hC he hsmall hb hdiff (htr a u hu t) hu hXt hXu 0

end Finn.Rigidity
