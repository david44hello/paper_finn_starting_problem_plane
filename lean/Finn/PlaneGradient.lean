-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ExtensionProjection
public import Finn.PlaneKernel
import Finn.PlaneBase
import Finn.PlaneEnergyBounds
import Finn.ExtensionBalance
import Finn.HeatPairSpace
import Finn.DirichletError

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Finn.PlaneGradient
open Adjoint Extension Vorticity Representation.Oseen

/-! ## Lemma 9. Projection of the gradient of the heat flow

For each column the pressure correction is a gradient in the integration
variable. Its potential and first derivatives are in L². We first extend
solenoidal testing to these potentials, then identify the Gaussian part.
-/

variable {u v : Field} {a b : ℝ}

private theorem test_mem {g : Scalar} (hg : SmoothTest univ g) : MemLp g 2 volume :=
  hg.1.continuous.memLp_of_hasCompactSupport hg.2.1

private theorem int_component {g : Scalar} (hv : MemLp v 2 volume) (i : Fin 2)
    (hg : MemLp g 2 volume) : Integrable (fun z => v z i * g z) :=
  (hv.eval_piLp i).integrable_mul hg

/-- Weak solenoidality passes to any classical coordinate derivative in L². -/
theorem solenoidal_Dx (hv : MemLp v 2 volume) (hs : Solenoidal univ v)
    (hd : Differentiable ℝ v) (j : Fin 2) (hj : MemLp (Dx j v) 2 volume) :
    Solenoidal univ (Dx j v) := by
  intro g hg
  have hm (i) := test_mem (Dirichlet.test_Dx hg i)
  have hdm (i) := test_mem (Dirichlet.test_Dx (Dirichlet.test_Dx hg j) i)
  have he (i : Fin 2) : (∫ z, Dx j v z i * Dx i g z) =
      -(∫ z, v z i * Dx i (Dx j g) z) := by
    have hp (z : Plane) : Dx j v z i = Dx j (fun y => v y i) z := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z (hd z).hasFDerivAt
      exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (axis j)) h.fderiv).symm
    have hl := int_component hj i (hm i)
    have hr := int_component hv i (hdm i)
    simp_rw [hp] at hl ⊢
    rw [Dx_comm hg.1 i j] at hr ⊢
    exact neg_eq_iff_eq_neg.mp (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun y => v y i) (g := Dx i g) (v := axis j) hl hr
      ((hv.eval_piLp i).integrable_mul (hm i))
      (fun y _ => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hd y))
      (fun y _ => (smooth_Dx hg.1 i).differentiable (by simp) y)).symm
  have hh := hs _ (Dirichlet.test_Dx hg j)
  rw [dx, Measure.restrict_univ] at hh ⊢
  rw [integral_finsetSum _ (fun i _ => int_component hj i (hm i))]
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _
    (fun i _ => int_component hv i (hdm i)), hh, neg_zero]

/-- Admissibility of smooth H¹ potentials on the whole plane. -/
theorem gradient_zero (hv : MemLp v 2 volume) (hs : Solenoidal univ v)
    {g : Scalar} (hg : ContDiff ℝ ∞ g) (hm : MemLp g 2 volume)
    (hd : ∀ i, MemLp (Dx i g) 2 volume) :
    Integrable (fun z => ∑ i, v z i * Dx i g z) ∧
    (∫ z, ∑ i, v z i * Dx i g z) = 0 := by
  refine ⟨integrable_finsetSum _ (fun i _ => int_component hv i (hd i)), ?_⟩
  obtain ⟨B,hB,hcut⟩ := Dirichlet.exists_cut
  choose η hη using fun n : ℕ => hcut (n+1) (by positivity)
  let F (n : ℕ) (z : Plane) := ∑ i, v z i * Dx i (η n ^ 4 * g) z
  let M (z : Plane) := ∑ i, ‖v z i‖ * (‖Dx i g z‖ + B * ‖g z‖)
  have hi : Integrable M := integrable_finsetSum _ fun i _ =>
    (hv.eval_piLp i).norm.integrable_mul ((hd i).norm.add (hm.norm.const_smul B))
  have hF (n) : Integrable (F n) := integrable_finsetSum _ fun i _ =>
    int_component hv i (test_mem (Dirichlet.test_Dx ((hη n).product hg) i))
  have hzero (n) : (∫ z, F n z) = 0 := by
    simpa only [dx, Measure.restrict_univ, F] using hs _ ((hη n).product hg)
  have ht : Tendsto (fun n => ∫ z, F n z) atTop (𝓝 (∫ z, ∑ i, v z i * Dx i g z)) := by
    refine tendsto_integral_of_dominated_convergence M (fun n => (hF n).1) hi ?_ ?_
    · intro n
      refine ae_of_all _ fun z => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Dx_mul (g := η n ^ 4) ((hη n).smooth.pow _) hg, Pi.add_apply,
        Pi.mul_apply, Pi.mul_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Pi.pow_apply, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ((hη n).values z).1
          ((hη n).values z).2)
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (((hη n).first_bound i z).trans
          (div_le_self hB (by simp))) (norm_nonneg _)
    · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (radius z))]
        with n hn
      have he := (hη n).agree g (x := z) (by change radius z < n + 1; linarith)
      simp only [F, Dx, he.fderiv_eq]
  simp_rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

open PlaneEnergy in
private theorem radial_mem (ha : 0 < a) {f : Field} (hf : Continuous f) {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ y, ‖f y‖ ≤ C * ((radius y + Real.sqrt a)^2)⁻¹) :
    MemLp f 2 volume := by
  apply (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
  rw [← two_eq hf.aestronglyMeasurable]
  have h : two volume (fun y => ‖f y‖ₑ) ≤
      two volume (fun y => ENNReal.ofReal C * radial 2 a y) := by
    refine two_mono (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← ofReal_norm, radial, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hle y)
  rw [two_const_mul _ ENNReal.ofReal_ne_top] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((radial_two ha).trans_lt (by unfold lag; finiteness)))

private theorem first_mem (ha : 0 < a) (j : Fin 2) : MemLp (first j a) 2 volume :=
  radial_mem ha (PlaneKernel.smooth_first a j).continuous (by norm_num : (0 : ℝ) ≤ 72)
    (first_le ha j)

private theorem second_mem (ha : 0 < a) (i j : Fin 2) : MemLp (second i j a) 2 volume := by
  refine radial_mem ha (PlaneKernel.smooth_second a i j).continuous
    (by positivity : 0 ≤ 704 / Real.sqrt a) fun y => (second_le ha i j y).trans ?_
  have hr : 0 ≤ radius y := Real.sqrt_nonneg _
  have hs := Real.sqrt_pos.mpr ha
  rw [pow_succ, mul_inv, ← mul_assoc, div_eq_mul_inv, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (inv_anti₀ hs (le_add_of_nonneg_left hr))
    (by norm_num)) (by positivity)

private theorem Dx_reflect {g : Scalar} (hg : ContDiff ℝ ∞ g) (x : Plane) (i : Fin 2) :
    Dx i (fun z => g (x-z)) = fun z => -Dx i g (x-z) := by
  funext z
  have he := (hg.differentiable (by simp) (x-z)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x)
  change fderiv ℝ (g ∘ fun y => x-y) z (axis i) = _
  simp [he.fderiv, Dx]

private theorem second_comm (a : ℝ) (i j : Fin 2) :
    second i j a = second j i a := by
  ext y k
  have hr := PlaneKernel.smooth_regularized a
  have hc := Dx_comm (contDiff_euclidean.mp hr k) j i
  have he (l) : Dx l (fun z => regularized a z k) = fun z => first l a z k := by
    funext z
    rw [← Dx_proj hr, dx_regularized]
  rw [he, he] at hc
  rw [← dx_first, ← dx_first, Dx_proj (PlaneKernel.smooth_first a i),
    Dx_proj (PlaneKernel.smooth_first a j)]
  exact congrFun hc y

/-- The derivative of the curl gives the scalar part of the projected kernel. -/
private theorem second_curl (ha : 0 < a) (j : Fin 2) (y : Plane) :
    second 0 j a y 1 - second 1 j a y 0 = Dx j (heatDensity a) y := by
  have he : heatDensity a = (fun z => first 0 a z 1) - (fun z => first 1 a z 0) := by
    funext z
    simpa only [dx_regularized, Pi.sub_apply] using (curl_regularized ha z).symm
  have hd (i k) := (contDiff_euclidean.mp (PlaneKernel.smooth_first a i) k).differentiable
    (by simp)
  rw [he, Dx, fderiv_sub (hd 0 1 y) (hd 1 0 y), ← dx_first, ← dx_first,
    Dx_proj (PlaneKernel.smooth_first a 0), Dx_proj (PlaneKernel.smooth_first a 1)]
  rfl

private theorem second_div (a : ℝ) (j : Fin 2) (y : Plane) :
    second 0 j a y 0 + second 1 j a y 1 = 0 := by
  have he : (fun z => first 0 a z 0) + (fun z => first 1 a z 1) = (0 : Scalar) := by
    funext z
    simpa only [divV, Fin.sum_univ_two, dx_regularized, Pi.add_apply, Pi.zero_apply]
      using div_regularized a z
  have hd (i) := contDiff_euclidean.mp (PlaneKernel.smooth_first a i) i
  rw [← dx_first, ← dx_first, Dx_proj (PlaneKernel.smooth_first a 0),
    Dx_proj (PlaneKernel.smooth_first a 1), ← Pi.add_apply, ← Dx_add (hd 0) (hd 1), he]
  simp [Dx]

/-- The correction in one output coordinate, prior to its sign. -/
private theorem correction_zero (ha : 0 < a) (x : Plane) (j k : Fin 2)
    (hv : MemLp v 2 volume) (hs : Solenoidal univ v) :
    Integrable (fun z => ∑ i, v z i * -second i j a (x-z) k) ∧
    (∫ z, ∑ i, v z i * -second i j a (x-z) k) = 0 := by
  let q := fun z => first j a (x-z) k
  have h := PlaneKernel.smooth_first a j
  have hq : ContDiff ℝ ∞ q := (contDiff_euclidean.mp h k).comp (contDiff_const.sub contDiff_id)
  have hm : MemLp q 2 volume :=
    ((first_mem ha j).eval_piLp k).comp_measurePreserving (volume.measurePreserving_sub_left x)
  have he (i) : Dx i q = fun z => -second i j a (x-z) k := by
    unfold q
    rw [Dx_reflect (contDiff_euclidean.mp h k)]
    simp_rw [← Dx_proj h, dx_first, second_comm a j i]
  have hd (i) : MemLp (Dx i q) 2 volume := by
    rw [he]
    exact (((second_mem ha i j).eval_piLp k).comp_measurePreserving
      (volume.measurePreserving_sub_left x)).neg
  simpa only [he] using gradient_zero hv hs hq hm hd

private theorem density_Dx_mem (ha : 0 < a) (j : Fin 2) :
    MemLp (Dx j (heatDensity a)) 2 volume := by
  have he : Dx j (heatDensity a) =
      (fun z => second 0 j a z 1) - (fun z => second 1 j a z 0) :=
    funext fun y => (second_curl ha j y).symm
  rw [he]
  exact ((second_mem ha 0 j).eval_piLp 1).sub ((second_mem ha 1 j).eval_piLp 0)

private def column (j : Fin 2) (a : ℝ) (y : Plane) (w : Vec) : Vec :=
  ∑ i, -U w i • second i j a y

/-- At y = x - z the two coordinates pair w with the z-gradients of
the second and the negated first components of the j-th derivative of
the regularized inverse curl. Reflection accounts for the minus signs. -/
private def correction (j k : Fin 2) (a : ℝ) (y : Plane) (w : Vec) : ℝ :=
  if k = 0 then ∑ i, w i * -second i j a y 1 else -(∑ i, w i * -second i j a y 0)

private theorem column_eq (ha : 0 < a) (y : Plane) (j k : Fin 2) (w : Vec) :
    column j a y w k = (Dx j (heatDensity a) y • w) k + correction j k a y w := by
  rw [← second_curl ha]
  have hd := eq_neg_of_add_eq_zero_left (second_div a j y)
  fin_cases k <;> simp [column, U, correction, Fin.sum_univ_two, hd] <;> ring

/-- On a solenoidal column the Oseen contraction agrees in the integral
with the derivative of the scalar Gaussian, including absolute convergence. -/
private theorem column_integral (ha : 0 < a) (x : Plane) (j : Fin 2)
    (hv : MemLp v 2 volume) (hs : Solenoidal univ v) :
    Integrable (fun z => column j a (x-z) (v z)) ∧
    (∫ z, column j a (x-z) (v z)) = ∫ z, Dx j (heatDensity a) (x-z) • v z := by
  have hc (k) : Integrable (fun z => correction j k a (x-z) (v z)) ∧
      (∫ z, correction j k a (x-z) (v z)) = 0 := by
    unfold correction
    by_cases hk : k = 0
    · simpa only [ite_eq_left hk] using correction_zero ha x j 1 hv hs
    · simp only [ite_eq_right hk]
      obtain ⟨hi,he⟩ := correction_zero ha x j 0 hv hs
      exact ⟨hi.neg, by rw [integral_neg, he, neg_zero]⟩
  have hi : Integrable (fun z => Dx j (heatDensity a) (x-z) • v z) :=
    memLp_one_iff_integrable.mp (((density_Dx_mem ha j).comp_measurePreserving
      (volume.measurePreserving_sub_left x)).smul hv)
  have hl : Integrable (fun z => column j a (x-z) (v z)) := by
    refine integrable_piLp_iff.mpr fun k => ?_
    simp_rw [column_eq ha]
    exact (hi.eval_piLp k).add (hc k).1
  refine ⟨hl, ?_⟩
  ext k
  let hp := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k
  change hp _ = hp _
  rw [← hp.integral_comp_comm hl, ← hp.integral_comp_comm hi]
  change (∫ z, column j a (x-z) (v z) k) =
    ∫ z, (Dx j (heatDensity a) (x-z) • v z) k
  simp_rw [column_eq ha]
  rw [integral_add (hi.eval_piLp k) (hc k).1, (hc k).2, add_zero]

/-! ### Gaussian calculus at positive lag -/

private theorem zero_drift (a : ℝ) : HeatPair.K 0 a 0 = heatDensity a := by
  funext y
  simp [HeatPair.K_eq, FreeLift.displacement, show ((0,0) : Plane) = 0 from rfl]

private theorem smooth_density (a : ℝ) : ContDiff ℝ ∞ (heatDensity a) := by
  rw [← zero_drift]
  exact FreeLift.smooth_kernel _ _ _

private theorem density_bounds (ha : 0 < a) (j : Fin 2) (y : Plane) :
    ‖Dx j (heatDensity a) y‖ ≤ HeatPair.coeff a * heatDensity (2*a) y ∧
    ‖Dx j (Dx j (heatDensity a)) y‖ ≤ HeatPair.coeff a * heatDensity (2*a) y := by
  simpa only [zero_drift, HeatPair.wide, FreeLift.displacement, Pi.zero_apply,
    intervalIntegral.integral_zero, sub_zero, show ((0,0) : Plane) = 0 from rfl,
    Real.norm_eq_abs] using HeatPair.derivative_bounds ha 0 y j

private theorem density_Dxx_mem (ha : 0 < a) (j : Fin 2) :
    MemLp (Dx j (Dx j (heatDensity a))) 2 volume :=
  ((heatDensity_memLp (by positivity : 0 < 2*a)).const_smul (HeatPair.coeff a)).mono'
    (smooth_Dx (smooth_Dx (smooth_density a) j) j).continuous.aestronglyMeasurable
    (ae_of_all _ fun y => (density_bounds ha j y).2)

private theorem lap_density (ha : 0 < a) (y : Plane) :
    (∑ j, Dx j (Dx j (heatDensity a)) y) = densityRate a y := by
  have h := HeatPair.K'_backward 0 ha y
  have hk : HeatPair.K' 0 a 0 y =
      heatDensity a y * (1 / a - (y.1^2 + y.2^2) / (4*a^2)) := by
    simp [HeatPair.K', FreeLift.rate, FreeLift.kernel, FreeLift.displacement,
      show ((0,0) : Plane) = 0 from rfl]
  rw [hk, zero_drift, Pi.zero_apply, zero_mul, zero_sub] at h
  rw [Fin.sum_univ_two, ← neg_inj, ← h, densityRate,
    show radius y ^ 2 = y.1 ^ 2 + y.2 ^ 2 from Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Move one spatial derivative from the column to the Gaussian. -/
private theorem gaussian_parts (ha : 0 < a) (x : Plane) (j : Fin 2)
    (hv : MemLp v 2 volume) (hd : Differentiable ℝ v) (hj : MemLp (Dx j v) 2 volume) :
    Integrable (fun z => Dx j (Dx j (heatDensity a)) (x-z) • v z) ∧
    (∫ z, Dx j (heatDensity a) (x-z) • Dx j v z) =
      ∫ z, Dx j (Dx j (heatDensity a)) (x-z) • v z := by
  let q := fun z => Dx j (heatDensity a) (x-z)
  have hq : ContDiff ℝ ∞ q :=
    (smooth_Dx (smooth_density a) j).comp (contDiff_const.sub contDiff_id)
  have hm : MemLp q 2 volume := (density_Dx_mem ha j).comp_measurePreserving
    (volume.measurePreserving_sub_left x)
  have he : Dx j q = fun z => -Dx j (Dx j (heatDensity a)) (x-z) :=
    Dx_reflect (smooth_Dx (smooth_density a) j) x j
  have hi : Integrable (fun z => Dx j (Dx j (heatDensity a)) (x-z) • v z) :=
    memLp_one_iff_integrable.mp (((density_Dxx_mem ha j).comp_measurePreserving
      (volume.measurePreserving_sub_left x)).smul hv)
  have hi' : Integrable (fun z => Dx j q z • v z) := by
    simp_rw [he, neg_smul]
    exact hi.neg
  refine ⟨hi, ?_⟩
  have hp : (∫ z, q z • Dx j v z) = -(∫ z, Dx j q z • v z) :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := q) (g := v) (v := axis j)
      hi' (memLp_one_iff_integrable.mp (hm.smul hj)) (memLp_one_iff_integrable.mp (hm.smul hv))
      (fun z _ => hq.differentiable (by simp) z) (fun z _ => hd z)
  simp_rw [he, neg_smul, integral_neg, neg_neg] at hp
  exact hp

/-- Projection of the divergence of a gradient, for any differentiable
solenoidal H¹ field on the plane. -/
theorem projected_rate (ha : 0 < a) (x : Plane) (hv : MemLp v 2 volume)
    (hs : Solenoidal univ v) (hd : Differentiable ℝ v)
    (hm : ∀ j, MemLp (Dx j v) 2 volume) :
    Integrable (fun z => divergence a (x-z) (grad v z)) ∧
    (∫ z, divergence a (x-z) (grad v z)) = rate v a x := by
  have he (z : Plane) : divergence a (x-z) (grad v z) =
      ∑ j, column j a (x-z) (Dx j v z) := by
    change (∑ i, ∑ j, A (grad v z) i j • second i j a (x-z)) = _
    rw [Finset.sum_comm]
    rfl
  have hc (j) := column_integral ha x j (hm j) (solenoidal_Dx hv hs hd j (hm j))
  have hg (j) := gaussian_parts ha x j hv hd (hm j)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => (hc j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hc j).1)]
  simp_rw [fun j => (hc j).2, fun j => (hg j).2]
  rw [← integral_finsetSum _ (fun j _ => (hg j).1)]
  simp only [← Finset.sum_smul, lap_density ha, rate]

/-! ### Spatial regularity of heat applied to an L² field -/

private theorem density_fderiv_bound (hb : 0 < b) (y : Plane) :
    ‖fderiv ℝ (heatDensity b) y‖ ≤ 2 * HeatPair.coeff b * heatDensity (2*b) y := by
  have h (i) := (density_bounds hb i y).1
  have hn := (norm_nonneg _).trans (h 0)
  rw [mul_assoc, two_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hn hn) fun z => ?_
  have hz : z = z.1 • axis 0 + z.2 • axis 1 := by ext <;> simp [axis]
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul (h 0) (norm_fst_le z) (norm_nonneg _) hn
  · rw [norm_smul, mul_comm]
    exact mul_le_mul (h 1) (norm_snd_le z) (norm_nonneg _) hn

private theorem mem_heat (hu : MemLp u 2 volume) (hb : 0 < b) :
    MemLp (heat u b) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    ((heat_contraction hu hb).trans_lt hu.eLpNorm_lt_top)

/-- The scalar convolution of the norms is in L², by heat contraction
applied to the field with only its first coordinate nonzero. -/
private theorem mem_heat_norm (hu : MemLp u 2 volume) (hb : 0 < b) :
    MemLp (fun x => ∫ z, ‖heatDensity b (x-z) • u z‖) 2 volume := by
  let w := fun z => ‖u z‖ • e₁
  have hw : MemLp w 2 volume := by
    refine hu.norm.mono' (hu.aestronglyMeasurable.norm.smul aestronglyMeasurable_const)
      (ae_of_all _ fun z => ?_)
    have he : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.norm_eq]
    simp [w, norm_smul, he]
  have he (x : Plane) : (∫ z, ‖heatDensity b (x-z) • u z‖) = heat w b x 0 := by
    let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    change _ = p (∫ z, heatDensity b (x-z) • w z)
    rw [← p.integral_comp_comm (integrable_heat hw hb x)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change ‖heatDensity b (x-z) • u z‖ = (heatDensity b (x-z) • w z) 0
    simp [norm_smul, Real.norm_of_nonneg (heatDensity_nonneg hb _), w, e₁]
  simp_rw [he]
  exact (mem_heat hw hb).eval_piLp 0

private def heatSlope (u : Field) (b : ℝ) (x z : Plane) : Plane →L[ℝ] Vec :=
  (fderiv ℝ (heatDensity b) (x-z)).smulRight (u z)

private theorem slope_meas (hu : MemLp u 2 volume) (b : ℝ) (x : Plane) :
    AEStronglyMeasurable (heatSlope u b x) volume := by
  have hc : Continuous (fun p : (Plane →L[ℝ] ℝ) × Vec => p.1.smulRight p.2) :=
    (StrongDual.smulRightL ℝ Plane Vec).continuous₂
  have hm : Continuous (fun z : Plane => fderiv ℝ (heatDensity b) (x-z)) :=
    ((smooth_density b).continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
  exact (hc.comp_aestronglyMeasurable (hm.aestronglyMeasurable.prodMk hu.aestronglyMeasurable) :)

private theorem slope_bound (hb : 0 < b) {x y : Plane} (hy : radius (x-y)^2 < 2*b)
    (z : Plane) :
    ‖heatSlope u b y z‖ ≤ (2 * HeatPair.coeff b * (8 * Real.exp 1)) *
      ‖heatDensity (4*(2*b)) (x-z) • u z‖ := by
  have hc : 0 ≤ 2 * HeatPair.coeff b := by unfold HeatPair.coeff; positivity
  have hh := density_bound (s := 2*b) (show 0 < 2*b by positivity)
    (by linarith) (by linarith) hy z
  rw [heatSlope, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    Real.norm_of_nonneg (heatDensity_nonneg (by positivity) _), ← mul_assoc,
    mul_assoc (2 * HeatPair.coeff b)]
  exact mul_le_mul_of_nonneg_right ((density_fderiv_bound hb _).trans
    (mul_le_mul_of_nonneg_left hh hc)) (norm_nonneg _)

private theorem heat_derivative (hu : MemLp u 2 volume) (hb : 0 < b) (x : Plane) :
    HasFDerivAt (heat u b) (∫ z, heatSlope u b x z) x := by
  have hn : {y : Plane | radius (x-y)^2 < 2*b} ∈ 𝓝 x := by
    have hc : Continuous (fun y : Plane => radius (x-y)^2) := by unfold radius; fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [radius]; positivity))
  have hi := (integrable_heat hu (by positivity : 0 < 4*(2*b)) x).norm.const_mul
    (2 * HeatPair.coeff b * (8 * Real.exp 1))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => heatDensity b (y-z) • u z) (F' := heatSlope u b) hn
    (Eventually.of_forall fun y => (integrable_heat hu hb y).1)
    (integrable_heat hu hb x) (slope_meas hu b x)
    (ae_of_all _ fun z y hy => slope_bound hb hy z) hi ?_
  refine ae_of_all _ fun z y _ => ?_
  have hd := (smooth_density b).differentiable (by simp) (y-z)
  exact ((hasFDerivAt_comp_sub z).mpr hd.hasFDerivAt).smul_const (u z)

theorem heat_regular (hu : MemLp u 2 volume) (hb : 0 < b) :
    Differentiable ℝ (heat u b) ∧ ∀ j, MemLp (Dx j (heat u b)) 2 volume := by
  refine ⟨fun x => (heat_derivative hu hb x).differentiableAt, fun j => ?_⟩
  let C := 2 * HeatPair.coeff b * (8 * Real.exp 1)
  have ht : 0 < 4*(2*b) := by positivity
  refine ((mem_heat_norm hu ht).const_smul C).mono'
    (measurable_fderiv_apply_const ℝ (heat u b) (axis j)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hi := (integrable_heat hu ht x).norm.const_mul C
  have hm := norm_integral_le_of_norm_le (f := heatSlope u b x) hi
    (ae_of_all _ fun z => slope_bound hb (x := x) (y := x) (by simp [radius]; positivity) z)
  rw [Dx, (heat_derivative hu hb x).fderiv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hj : ‖axis j‖ = 1 := by fin_cases j <;> simp [axis, Prod.norm_def]
  rw [hj, mul_one]
  rw [integral_const_mul] at hm
  exact hm

/-- Differentiate the semigroup identity at a positive outer lag. -/
theorem rate_semigroup (hu : MemLp u 2 volume) (ha : 0 < a) (hb : 0 < b) (x : Plane) :
    rate (heat u b) a x = rate u (a+b) x := by
  have hd : HasDerivAt (fun r => heat u (r+b) x) (rate u (a+b) x) a := by
    simpa only [Function.comp_def, one_smul] using
      (heat_rate hu (add_pos ha hb) x).2.scomp a ((hasDerivAt_id' a).add_const b)
  refine (heat_rate (mem_heat hu hb) ha x).2.unique (hd.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds ha] with r hr
  exact heat_semigroup hu hr hb x

/-- Lemma 9, the projected kernel input for the negative-time extension.
Both lags are positive. No regularity of the datum beyond Datum is required. -/
theorem projectedGradient (u : Field) (hu : Datum univ u) :
    ProjectedGradient divergence u := by
  intro a b ha hb x
  have hm : MemLp u 2 volume := by simpa only [dx, Measure.restrict_univ] using hu.1
  have hs : Solenoidal univ (heat u b) := by
    simpa only [sub_zero] using PlaneBase.solenoidal (q := 2) hm hu.2 hb
      (integrable_heat hm hb) 0
  obtain ⟨hd,hg⟩ := heat_regular hm hb
  obtain ⟨hi,he⟩ := projected_rate ha x (mem_heat hm hb) hs hd hg
  exact ⟨hi, he.trans (rate_semigroup hm ha hb x)⟩

end Finn.PlaneGradient
