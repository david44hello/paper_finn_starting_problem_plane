-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Poincare
import Finn.Compact

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.CenteredProof

open Poincare

/-! ## Centered Poincaré inequality for the weak gradient in Lemma 9

Integrate from each endpoint to the midpoint. For either half, the moving
endpoint has coefficient at least 1/2, so the inverse Jacobian is at most 4.
The two-point estimate passes to the graph closure before choosing a center.
-/

variable {r : ℝ} {x y : Plane} {u : Field}

private def path (x y : Plane) (t : ℝ) : Plane :=
  (1 - t / 2) • x + (t / 2) • y

private def step (x y : Plane) : Plane := (1 / 2 : ℝ) • (y - x)

private theorem path_deriv (x y : Plane) (t : ℝ) :
    HasDerivAt (path x y) (step x y) t := by
  have he : path x y = fun s : ℝ => x + s • step x y := by
    funext s
    unfold path step
    module
  rw [he]
  simpa using ((hasDerivAt_id' t).smul_const (step x y)).const_add x

private theorem path_mem (hx : x ∈ disk r) (hy : y ∈ disk r) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : path x y t ∈ disk r := by
  let e := Complex.equivRealProdCLM.symm
  have he (z : Plane) : ‖e z‖ = radius z := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [radius, sq]
    rfl
  have hm {z : Plane} : z ∈ disk r ↔ e z ∈ Metric.ball (0 : ℂ) r := by
    simp [disk, Metric.mem_ball, he]
  rw [hm, path, map_add, map_smul, map_smul]
  exact convex_ball (0 : ℂ) r (hm.mp hx) (hm.mp hy)
    (by linarith [ht.2]) (by linarith [ht.1]) (by ring)

private theorem unit_jensen {f : ℝ → Vec} (hf : Continuous f) :
    ENNReal.ofReal (‖∫ t in Ioc (0 : ℝ) 1, f t‖ ^ 2) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖f t‖ ^ 2) := by
  let : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
  have hc : ConvexOn ℝ univ (fun z : Vec => ‖z‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hi : IntegrableOn (fun t => ‖f t‖ ^ 2) (Ioc (0 : ℝ) 1) :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj := hc.map_integral_le (by fun_prop) isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hi
  exact (ENNReal.ofReal_le_ofReal hj).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _))

private theorem deriv_bound (hx : x ∈ disk r) (hy : y ∈ disk r) (u : Field) (z : Plane) :
    ‖fderiv ℝ u z (step x y)‖ ≤ 2 * r * ‖grad u z‖ := by
  have hb {w : Plane} (hw : w ∈ disk r) : |w.1| ≤ r ∧ |w.2| ≤ r :=
    ⟨(Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg w.2))).trans (le_of_lt hw),
      (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg w.1))).trans (le_of_lt hw)⟩
  have hs {a b : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) : |1 / 2 * (a - b)| ≤ r := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2,
      (abs_le.mp hb).1, (abs_le.mp hb).2]
  have h₀ : |(step x y).1| ≤ r := hs (hb hy).1 (hb hx).1
  have h₁ : |(step x y).2| ≤ r := hs (hb hy).2 (hb hx).2
  have he (v : Plane) : v = v.1 • axis 0 + v.2 • axis 1 := by
    ext <;> simp [axis]
  rw [he (step x y), map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, two_mul, add_mul]
  exact add_le_add (mul_le_mul h₀ (norm_le_pi_norm (grad u z) 0) (norm_nonneg _)
    (le_trans (abs_nonneg _) h₀)) (mul_le_mul h₁ (norm_le_pi_norm (grad u z) 1)
    (norm_nonneg _) (le_trans (abs_nonneg _) h₁))

private theorem grad_continuous (hu : ContDiff ℝ ∞ u) : Continuous (grad u) := by
  apply continuous_pi
  intro i
  exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Jensen on the unit interval after parametrizing a half segment. -/
private theorem half_pointwise (hu : ContDiff ℝ ∞ u) (hx : x ∈ disk r) (hy : y ∈ disk r) :
    ENNReal.ofReal (‖u (path x y 1) - u x‖ ^ 2) ≤
      ENNReal.ofReal ((2 * r) ^ 2) *
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖grad u (path x y t)‖ ^ 2) := by
  let f (t : ℝ) := fderiv ℝ u (path x y t) (step x y)
  have hf : Continuous f :=
    ((hu.continuous_fderiv (by simp)).comp
      (show Continuous (path x y) by unfold path; fun_prop)).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (u ∘ path x y) (f t) t :=
    ((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (path_deriv x y t)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hf.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, Function.comp_apply, Function.comp_apply,
    show path x y 0 = x by simp [path]] at he
  rw [← he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (unit_jensen hf).trans (lintegral_mono fun t => ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (deriv_bound hx hy u _) 2)

private theorem disk_open (r : ℝ) : IsOpen (disk r) :=
  isOpen_lt (show Continuous radius by unfold radius; fun_prop) continuous_const

private theorem disk_measurable (r : ℝ) : MeasurableSet (disk r) :=
  (disk_open r).measurableSet

/-- Only points of the same disk contribute to the change of variables. -/
private theorem affine_bound {g : Plane → ℝ≥0∞} (hg : Measurable g) (hy : y ∈ disk r)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫⁻ x in disk r, g (path x y t)) ≤ 4 * ∫⁻ z in disk r, g z := by
  let a := 1 - t / 2
  let b := (t / 2) • y
  let F := (disk r).indicator g
  have hF : Measurable F := hg.indicator (disk_measurable _)
  have ha : (1 : ℝ) / 2 ≤ a := by unfold a; linarith [ht.2]
  have ha' : 0 < a := by linarith
  have hdim : Module.finrank ℝ Plane = 2 := by norm_num [Plane, Module.finrank_prod]
  calc
    _ = ∫⁻ x in disk r, F (a • x + b) := by
      apply setLIntegral_congr_fun (disk_measurable _)
      intro x hx
      exact (indicator_of_mem (path_mem hx hy ht) g).symm
    _ ≤ ∫⁻ x, F (a • x + b) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal |(a ^ 2)⁻¹| * ∫⁻ z, F z := by
      rw [← lintegral_map (f := fun z => F (z + b)) (g := fun x : Plane => a • x)
        (hF.comp (by fun_prop)) (by fun_prop), Measure.map_addHaar_smul _ ha'.ne',
        hdim, lintegral_smul_measure, smul_eq_mul, lintegral_add_right_eq_self]
    _ ≤ _ := by
      rw [show (∫⁻ z, F z) = ∫⁻ z in disk r, g z from
        lintegral_indicator (disk_measurable _) g]
      apply mul_le_mul_left
      rw [abs_of_pos (by positivity), ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ (by positivity : 0 < a ^ 2)).mpr
        (by nlinarith))

private abbrev μ (r : ℝ) := volume.restrict (disk r)

private def half (u : Field) (x y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (‖u (path x y 1) - u x‖ ^ 2)

private theorem half_measurable (hu : Continuous u) :
    Measurable (Function.uncurry (half u)) := by
  have hp : Continuous (fun p : Plane × Plane => path p.1 p.2 1) := by
    unfold path
    fun_prop
  exact (((hu.comp hp).sub (hu.comp continuous_fst)).norm.pow 2).measurable.ennreal_ofReal

private theorem half_integral (hu : ContDiff ℝ ∞ u) (hy : y ∈ disk r) :
    (∫⁻ x, half u x y ∂μ r) ≤ ENNReal.ofReal ((2 * r) ^ 2) *
      (4 * ∫⁻ z, ENNReal.ofReal (‖grad u z‖ ^ 2) ∂μ r) := by
  let g (z : Plane) := ENNReal.ofReal (‖grad u z‖ ^ 2)
  have hg : Measurable g := ((grad_continuous hu).norm.pow 2).measurable.ennreal_ofReal
  have hm : Measurable (Function.uncurry (fun x t => g (path x y t))) := by
    apply hg.comp
    unfold path
    fun_prop
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((2 * r) ^ 2) *
          (∫⁻ t in Ioc (0 : ℝ) 1, g (path x y t)) ∂μ r :=
      lintegral_mono_ae ((ae_restrict_mem (disk_measurable r)).mono fun _ hx =>
        half_pointwise hu hx hy)
    _ = ENNReal.ofReal ((2 * r) ^ 2) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, g (path x y t) ∂μ r := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ ENNReal.ofReal ((2 * r) ^ 2) *
          ∫⁻ _t in Ioc (0 : ℝ) 1, 4 * ∫⁻ z, g z ∂μ r := by
      exact mul_le_mul_right (lintegral_mono_ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => affine_bound hg hy ht)) _
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

private def gap (u : Field) (p : Plane × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (‖u p.1 - u p.2‖ ^ 2)

private theorem gap_le (u : Field) (x y : Plane) :
    gap u (x, y) ≤ 2 * (half u x y + half u y x) := by
  have he : path y x 1 = path x y 1 := by unfold path; module
  have hb : ‖u x - u y‖ ≤ ‖u (path x y 1) - u x‖ + ‖u (path x y 1) - u y‖ := by
    rw [norm_sub_rev _ (u x)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  unfold gap half
  rw [he]
  refine (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    add_sq_le)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

private theorem norm_sq_integral {E : Type} [NormedAddCommGroup E] {f : Plane → E}
    (hf : AEStronglyMeasurable f (μ r)) :
    (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ r) = eLpNorm f 2 (μ r) ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [h]
  exact lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem symm_integral {α : Type} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {f : α → α → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {b : ℝ≥0∞}
    (h : (∫⁻ y, ∫⁻ x, f x y ∂ν ∂ν) ≤ b) :
    (∫⁻ p, 2 * (f p.1 p.2 + f p.2 p.1) ∂ν.prod ν) ≤ 2 * (b + b) := by
  have hm : Measurable (fun p : α × α => f p.1 p.2) := hf
  have hm' : Measurable (fun p : α × α => f p.2 p.1) := hf.comp measurable_swap
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hm,
    lintegral_prod_symm _ hm.aemeasurable, lintegral_prod _ hm'.aemeasurable]
  exact mul_le_mul_right (add_le_add h h) _

private theorem half_algebra (a b c : ℝ≥0∞) :
    2 * (a * (4 * b) * c + a * (4 * b) * c) = 16 * a * c * b := by ring

/-- Squared oscillation on the product disk. The factor of area will be
cancelled when taking an average in the second point. -/
private theorem smooth_bound (hu : ContDiff ℝ ∞ u) (r : ℝ) :
    (∫⁻ p, gap u p ∂(μ r).prod (μ r)) ≤
      (16 * ENNReal.ofReal ((2 * r) ^ 2) * μ r univ) * eLpNorm (grad u) 2 (μ r) ^ 2 := by
  let c := ENNReal.ofReal ((2 * r) ^ 2) * (4 * eLpNorm (grad u) 2 (μ r) ^ 2)
  have hh : (∫⁻ y, ∫⁻ x, half u x y ∂μ r ∂μ r) ≤ c * μ r univ := by
    rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (disk_measurable r)] with y hy
    exact (half_integral hu hy).trans_eq (by
      rw [norm_sq_integral (grad_continuous hu).aestronglyMeasurable])
  calc
    _ ≤ ∫⁻ p, 2 * (half u p.1 p.2 + half u p.2 p.1) ∂(μ r).prod (μ r) :=
      lintegral_mono fun p => gap_le u p.1 p.2
    _ ≤ 2 * (c * μ r univ + c * μ r univ) := symm_integral (half_measurable hu.continuous) hh
    _ = _ := half_algebra _ _ _

private theorem gap_measurable (hu : Continuous u) : Measurable (gap u) :=
  (((hu.comp continuous_fst).sub (hu.comp continuous_snd)).norm.pow 2).measurable.ennreal_ofReal

private theorem gap_fatou {f : ℕ → Field} (hf : ∀ n, Continuous (f n))
    (ha : ∀ᵐ x ∂μ r, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    (∫⁻ p, gap u p ∂(μ r).prod (μ r)) ≤
      liminf (fun n => ∫⁻ p, gap (f n) p ∂(μ r).prod (μ r)) atTop := by
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le (fun n => gap_measurable (hf n)))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae ha] with p hp hq
  exact (ENNReal.tendsto_ofReal (((hp.sub hq).norm).pow 2)).liminf_eq.ge

private theorem finite_area (r : ℝ) : μ r univ < ⊤ := by
  rw [μ, Measure.restrict_apply_univ]
  exact (Compact.volume_disk_le r).trans_lt (by finiteness)

private theorem area_ne_zero (hr : 0 < r) : μ r univ ≠ 0 := by
  rw [μ, Measure.restrict_apply_univ]
  exact (disk_open r).measure_ne_zero volume ⟨0, by simpa [disk, radius] using hr⟩

variable {G : Force}

/-- Fatou on pairs of points needs only almost-everywhere convergence of a
subsequence of the fields. For the gradients use the L² triangle inequality
on the disk and the whole-plane approximation error. -/
private theorem weak_bound (hu : ZeroTrace univ u G) (r : ℝ) :
    (∫⁻ p, gap u p ∂(μ r).prod (μ r)) ≤
      (16 * ENNReal.ofReal ((2 * r) ^ 2) * μ r univ) * eLpNorm G 2 (μ r) ^ 2 := by
  unfold ZeroTrace dx at hu
  rw [Measure.restrict_univ] at hu
  obtain ⟨_, _, f, hf, he, hd⟩ := hu
  obtain ⟨n, hn, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero he).exists_seq_tendsto_ae
  let c := 16 * ENNReal.ofReal ((2 * r) ^ 2) * μ r univ
  have hc : c ≠ ⊤ := (ENNReal.mul_lt_top (by finiteness) (finite_area r)).ne
  have ht := hd.add (tendsto_const_nhds (x := eLpNorm G 2 (μ r)))
  rw [zero_add] at ht
  have hl := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) ht) (.inr hc)
  refine (gap_fatou (f := fun k => f (n k)) (fun k => (hf _).1.continuous)
    (ae_mono Measure.restrict_le_self hae)).trans ?_
  refine le_trans (liminf_le_liminf ?_) (hl.comp hn.tendsto_atTop).liminf_eq.le
  filter_upwards with k
  refine (smooth_bound (hf (n k)).1 r).trans (mul_le_mul_right (pow_le_pow_left₀
    (by positivity) ?_ 2) _)
  calc
    _ = eLpNorm (grad (f (n k)) - G + G) 2 (μ r) := by rw [sub_add_cancel]
    _ ≤ eLpNorm (grad (f (n k)) - G) 2 (μ r) + eLpNorm G 2 (μ r) :=
      eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm (grad (f (n k)) - G) 2 volume + eLpNorm G 2 (μ r) :=
      add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl

private theorem gradient_bound (hG : AEStronglyMeasurable G (μ r)) :
    eLpNorm G 2 (μ r) ^ 2 ≤ dirichlet (disk r) G := by
  rw [← norm_sq_integral hG]
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [pi_norm_le_iff_of_nonneg (show 0 ≤ matrixSize (G z) from Real.sqrt_nonneg _)]
  intro i
  rw [matrixSize, Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact Finset.single_le_sum (f := fun j => ‖G z j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Choose a value of the field with squared oscillation at most the
average over all choices of the second point. -/
private theorem choose_center (hr : 0 < r) (hu : AEStronglyMeasurable u (μ r)) :
    ∃ m : Vec, mass (disk r) (fun x => u x - m) ≤
      (∫⁻ p, gap u p ∂(μ r).prod (μ r)) / μ r univ := by
  let : IsFiniteMeasure (μ r) := ⟨finite_area r⟩
  have hμ : μ r ≠ 0 := Measure.measure_univ_ne_zero.mp (area_ne_zero hr)
  have hm : AEMeasurable (gap u) ((μ r).prod (μ r)) :=
    ((hu.comp_fst.sub hu.comp_snd).norm.aemeasurable.pow_const (2 : ℕ)).ennreal_ofReal
  obtain ⟨y, hy⟩ := exists_le_laverage hμ hm.lintegral_prod_left'
  refine ⟨u y, ?_⟩
  rw [lintegral_prod_symm _ hm, ← laverage_eq]
  exact hy

/-- Centered L² Poincaré on any positive-radius disk, for the graph
closure on the plane. Only the Dirichlet energy on that disk enters. -/
theorem disk_bound (hr : 0 < r) (hu : ZeroTrace univ u G) :
    ∃ m : Vec, mass (disk r) (fun x => u x - m) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (8 * r) * dirichlet (disk r) G ^ (1 / 2 : ℝ) := by
  have hf := hu.1.aestronglyMeasurable
  have hg := hu.2.1.aestronglyMeasurable
  simp only [dx, Measure.restrict_univ] at hf hg
  obtain ⟨m, hm⟩ := choose_center hr hf.restrict
  refine ⟨m, ?_⟩
  rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
    mul_pow, ← ENNReal.rpow_two (_ ^ (2 : ℝ)⁻¹), ENNReal.rpow_inv_rpow (by norm_num)]
  have he : ENNReal.ofReal (8 * r) ^ 2 = 16 * ENNReal.ofReal ((2 * r) ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity), show (8 * r) ^ 2 = 16 * (2 * r) ^ 2 by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_ofNat]
  rw [he]
  refine hm.trans ?_
  rw [ENNReal.div_le_iff (area_ne_zero hr) (finite_area r).ne, mul_right_comm]
  exact (weak_bound hu r).trans (mul_le_mul_right (gradient_bound hg.restrict) _)

/-- The radius in the paper's comparison is twice the distance parameter R. -/
theorem centeredBound : Poincare.CenteredBound (fun R => 16 * R) := by
  intro R hR u G hu
  have hr : 0 < 2 * R := by linarith
  simpa only [show 8 * (2 * R) = 16 * R by ring] using disk_bound hr hu

/-- Discharges both spatial hypotheses of `Poincare.spaceTimeEstimate`. -/
theorem exists_centeredBound :
    ∃ A : ℝ → ℝ, (∀ R ≥ 4, 0 ≤ A R) ∧ Poincare.CenteredBound A :=
  ⟨fun R => 16 * R, fun _ hR => by linarith, centeredBound⟩

end Finn.CenteredProof
