-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Mixed
import Finn.CapacityPotential
import Finn.ExtensionHeat
import Finn.Far

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Mixed

variable {Ω : Set Plane} {u z : Field} {D : Force}

/-! ### A proof without a disk embedding hypothesis

Cut off the smooth approximants of the perturbation on a fixed square.
The larger square costs only local and wake mass. The background field
is still measured on the original near and far regions. -/

section Localization
open scoped ContDiff
open EnergyUnique

private def bump : ContDiffBump (0 : Plane) := ⟨2, 3, by norm_num, by norm_num⟩
private def box (Ω : Set Plane) := Ω ∩ Metric.closedBall (0 : Plane) 3

private theorem grad_continuous (h : ContDiff ℝ 1 u) : Continuous (grad u) :=
  continuous_pi fun _ => (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem bump_grad {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (⇑bump) y‖ ≤ M)
    (h : ContDiff ℝ 1 u) (x : Plane) :
    ‖grad (⇑bump • u) x‖ ≤ ‖grad u x‖ + M * ‖u x‖ := by
  have hM₀ := (norm_nonneg _).trans (hM x)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hχ : ContDiff ℝ 1 (⇑bump) := bump.contDiff
  have haxis : ‖axis i‖ = 1 := by fin_cases i <;> simp [axis, Prod.norm_def]
  have hd : ‖fderiv ℝ (⇑bump) x (axis i)‖ ≤ M := by
    simpa only [haxis, mul_one] using ((fderiv ℝ (⇑bump) x).le_opNorm (axis i)).trans
      (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  change ‖fderiv ℝ (⇑bump • u) x (axis i)‖ ≤ _
  rw [fderiv_smul (hχ.differentiable one_ne_zero x) (h.differentiable one_ne_zero x)]
  change ‖bump x • grad u x i + (fderiv ℝ (⇑bump) x (axis i)) • u x‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) bump.le_one).trans (norm_le_pi_norm (grad u x) i)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

private theorem localized_smooth {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (⇑bump) y‖ ≤ M)
    (hu : SmoothTest Ω u) :
    eLpNorm u 4 (dx (near Ω)) ^ 2 ≤ ladyConstant * (eLpNorm u 2 (dx (box Ω)) *
      (eLpNorm (grad u) 2 (dx Ω) + ENNReal.ofReal M * eLpNorm u 2 (dx (box Ω)))) := by
  let f : Field := ⇑bump • u
  have h : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  have hf : ContDiff ℝ 1 f := bump.contDiff.smul h
  have hs : tsupport f ⊆ box Ω := by
    refine subset_inter ((tsupport_smul_subset_right (⇑bump) u).trans hu.2.2) ?_
    exact (tsupport_smul_subset_left (⇑bump) u).trans bump.tsupport_eq.subset
  have hgs : Function.support (grad f) ⊆ box Ω := by
    intro x hx
    by_contra hn
    apply hx
    funext i
    exact not_not.mp fun hi => hn (hs (tsupport_fderiv_apply_subset ℝ (axis i)
      (subset_tsupport (Dx i f) hi)))
  have he : u =ᵐ[dx (near Ω)] f := by
    have hm : MeasurableSet (disk 2) := measurableSet_lt (by unfold radius; fun_prop) measurable_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (show near Ω ⊆ disk 2 from
      inter_subset_right) (ae_restrict_mem hm)] with y hy
    have hb : bump y = 1 := bump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Capacity.norm_le_radius y).trans (le_of_lt hy))
    simp [f, hb]
  rw [eLpNorm_congr_ae he]
  refine (pow_le_pow_left₀ bot_le (eLpNorm_mono_measure f Measure.restrict_le_self) 2).trans
    ((lady_smooth hf (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Plane) 3) ((subset_tsupport _).trans (hs.trans inter_subset_right)))).trans
    (mul_le_mul_right (mul_le_mul' ?_ ?_) _))
  · rw [← eLpNorm_restrict_eq_of_support_subset hf.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans hs)]
    refine eLpNorm_mono hf.continuous.aestronglyMeasurable fun x => ?_
    rw [show f x = bump x • u x from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) bump.le_one
  · rw [← eLpNorm_restrict_eq_of_support_subset (grad_continuous hf).aestronglyMeasurable hgs]
    have hm : eLpNorm (grad f) 2 (dx (box Ω)) ≤
        eLpNorm ((fun x => ‖grad u x‖) + M • (fun x => ‖u x‖)) 2 (dx (box Ω)) :=
      eLpNorm_mono_real (grad_continuous hf).aestronglyMeasurable (bump_grad hM h)
    refine (hm.trans (eLpNorm_add_le (by norm_num))).trans ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal ((norm_nonneg _).trans (hM 0)),
      eLpNorm_norm _ (grad_continuous h).aestronglyMeasurable,
      eLpNorm_norm _ h.continuous.aestronglyMeasurable]
    exact add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ inter_subset_left)) le_rfl

private theorem norm_with_error {E : Type} [NormedAddCommGroup E]
    (f g : Plane → E) {s : Set Plane} (hs : s ⊆ Ω) :
    eLpNorm f 2 (dx s) ≤ eLpNorm (f - g) 2 (dx Ω) + eLpNorm g 2 (dx s) := by
  have h := eLpNorm_add_le (μ := dx s) (f := f - g) (g := g) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)) le_rfl)

/-- Lower semicontinuity on the near region. The two L² errors are
controlled on the original domain by the defining approximants. -/
private theorem localized_lady {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (⇑bump) y‖ ≤ M)
    (hz : ZeroTrace Ω z D) :
    eLpNorm z 4 (dx (near Ω)) ^ 2 ≤ ladyConstant * (eLpNorm z 2 (dx (box Ω)) *
      (eLpNorm D 2 (dx Ω) + ENNReal.ofReal M * eLpNorm z 2 (dx (box Ω)))) := by
  have hsq {f : Field} (hf : AEStronglyMeasurable f (dx (near Ω))) :
      eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) 2 (dx (near Ω)) = eLpNorm f 4 (dx (near Ω)) ^ 2 := by
    rw [eLpNorm_norm_rpow f hf zero_lt_two, ENNReal.rpow_two]
    norm_num
  obtain ⟨hz, hD, f, hf, he, hd⟩ := hz
  have hμ : dx (near Ω) ≤ dx Ω := Measure.restrict_mono_set _ inter_subset_left
  have hzn := hz.aestronglyMeasurable.mono_measure hμ
  have hzb : MemLp z 2 (dx (box Ω)) := hz.mono_measure (Measure.restrict_mono_set _ inter_subset_left)
  obtain ⟨n, hn, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero he).exists_seq_tendsto_ae
  have ha := he.add (tendsto_const_nhds (x := eLpNorm z 2 (dx (box Ω))))
  have hb := hd.add (tendsto_const_nhds (x := eLpNorm D 2 (dx Ω)))
  rw [zero_add] at ha hb
  have hc := hb.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) ha
    (.inr ENNReal.ofReal_ne_top))
  have hfin := ENNReal.add_lt_top.mpr ⟨hD.eLpNorm_lt_top,
    ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M)) hzb.eLpNorm_lt_top⟩
  have hlim := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.mul ha (.inr hfin.ne) hc (.inr hzb.eLpNorm_ne_top))
    (.inr ladyConstant_lt_top.ne)
  rw [← hsq hzn]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb' => ?_
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun k x => ‖f (n k) x‖ ^ (2 : ℝ)) ?_ ?_ ?_ ?_
  · filter_upwards [(hlim.comp hn.tendsto_atTop).eventually (gt_mem_nhds hb')] with k hk
    rw [hsq (hf _).1.continuous.aestronglyMeasurable]
    have hu := norm_with_error (f (n k)) z (show box Ω ⊆ Ω from inter_subset_left)
    have hg := norm_with_error (grad (f (n k))) D (Subset.rfl (s := Ω))
    exact (localized_smooth hM (hf _)).trans ((mul_le_mul_right
      (mul_le_mul' hu (add_le_add hg (mul_le_mul_right hu _))) _).trans hk.le)
  · exact fun k => (((hf (n k)).1.continuous.norm).rpow_const
      (fun _ => Or.inr (by norm_num))).aestronglyMeasurable
  · exact (hzn.norm.aemeasurable.pow_const _).aestronglyMeasurable
  · filter_upwards [ae_mono hμ hae] with x hx
    exact hx.norm.rpow_const (Or.inr (by norm_num))

/-- The product norm on the plane makes the support square [-3,3]².
There the wake is at most 5, so on its far portion the unweighted
mass is at most 25 times the weighted mass. -/
private theorem box_bound (hz : MemLp z 2 (dx Ω)) :
    eLpNorm z 2 (dx (box Ω)) ^ 2 ≤
      25 * (eLpNorm z 2 (dx (near Ω)) ^ 2 + wakeSlice z) := by
  let A := far ∩ Metric.closedBall (0 : Plane) 3
  have hm : MeasurableSet A :=
    (show MeasurableSet far from measurableSet_le measurable_const (by unfold radius; fun_prop)).inter
      Metric.isClosed_closedBall.measurableSet
  have hs : box Ω ⊆ near Ω ∪ A := by
    rintro y ⟨hy,hr⟩
    rcases lt_or_ge (radius y) 2 with hl|hg
    · exact Or.inl ⟨hy,hl⟩
    · exact Or.inr ⟨hg,hr⟩
  have hs₁ : dx (box Ω) ≤ dx Ω := Measure.restrict_mono_set _ inter_subset_left
  have hs₂ : dx (near Ω) ≤ dx Ω := Measure.restrict_mono_set _ inter_subset_left
  rw [norm_two_sq (hz.mono_measure hs₁).aestronglyMeasurable,
    norm_two_sq (hz.mono_measure hs₂).aestronglyMeasurable, mul_add]
  refine (lintegral_mono_set hs).trans ((lintegral_union_le _ _ _).trans
    (add_le_add (le_mul_of_one_le_left' (by norm_num)) ?_))
  unfold wakeSlice
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine le_trans ?_ (lintegral_mono_set (show A ⊆ far from inter_subset_left))
  refine setLIntegral_mono' hm fun y hy => ?_
  have hp : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hy.1)
  have hb : wake y ≤ 5 := by
    have h := hy.2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, max_le_iff] at h
    have ha : Real.sqrt |y.1| ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr
      (h.1.trans (by norm_num))
    exact (add_le_add ha h.2).trans_eq (by norm_num)
  have he : 1 ≤ 25 * (wake y ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    nlinarith
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat (n := 25),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 25), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) he)

private theorem grad_bound (hD : MemLp D 2 (dx Ω)) :
    eLpNorm D 2 (dx Ω) ^ 2 ≤ Poincare.dirichlet Ω D := by
  rw [norm_two_sq hD.aestronglyMeasurable]
  refine lintegral_mono fun y => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (Extension.norm_le_matrixSize _) _)

private theorem three_four (z : Field) :
    eLpNorm z 3 (dx (near Ω)) ≤
      eLpNorm z 4 (dx (near Ω)) * (16 : ℝ≥0∞) ^ (1 / 12 : ℝ) := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (by norm_num : (3:ℝ≥0∞) ≤ 4) (by norm_num)).trans (mul_le_mul_right ?_ _)
  rw [dx, Measure.restrict_apply_univ]
  have hv := (measure_mono (show near Ω ⊆ disk 2 from inter_subset_right)).trans
    Poincare.volume_disk_two_le
  refine (ENNReal.rpow_le_rpow hv (by norm_num)).trans_eq ?_
  norm_num

private theorem product_bound {a b X M : ℝ≥0∞} (ha : a ^ 2 ≤ 25 * X) (hb : b ^ 2 ≤ X) :
    a * (b + M * a) ≤ (26 + M * 25) * X := by
  have hab : a * b ≤ a ^ 2 + b ^ 2 := by
    rw [sq, sq]
    rcases le_total a b with h|h
    · exact (mul_le_mul_left h _).trans le_add_self
    · exact (mul_le_mul_right h _).trans le_self_add
  calc
    _ = a * b + M * a ^ 2 := by ring
    _ ≤ (25 * X + X) + M * (25 * X) :=
      add_le_add (hab.trans (add_le_add ha hb)) (mul_le_mul_right ha _)
    _ = _ := by ring

/-- A universal constant for the local embedding with a wake remainder.
All estimates use the actual graph-closure gradient on the fluid. -/
theorem exists_weightedEmbedding : ∃ B : ℝ, 1 ≤ B ∧ WeightedEmbedding B := by
  have hc : ContDiff ℝ 1 (⇑bump) := bump.contDiff
  obtain ⟨M,hM⟩ := (bump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  let R := (16 : ℝ≥0∞) ^ (1 / 12 : ℝ)
  let C := ladyConstant * (26 + ENNReal.ofReal M * 25) * R ^ 2 + 1
  have hR : R < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by norm_num)
  have hC : C < ⊤ := by
    have hl := ladyConstant_lt_top
    unfold C
    finiteness
  refine ⟨C.toReal, ?_, ?_⟩
  · simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono hC.ne (show 1 ≤ C from le_add_self)
  intro Ω z D hz
  rw [ENNReal.ofReal_toReal hC.ne]
  let X := Poincare.dirichlet Ω D + (eLpNorm z 2 (dx (near Ω)) ^ 2 + wakeSlice z)
  have ha : eLpNorm z 2 (dx (box Ω)) ^ 2 ≤ 25 * X :=
    (box_bound hz.1).trans (mul_le_mul_right le_add_self _)
  have hb : eLpNorm D 2 (dx Ω) ^ 2 ≤ X := (grad_bound hz.2.1).trans le_self_add
  have hp := (localized_lady hM hz).trans (mul_le_mul_right
    (product_bound (M := ENNReal.ofReal M) ha hb) _)
  calc
    _ ≤ (eLpNorm z 4 (dx (near Ω)) * R) ^ 2 + X :=
      add_le_add (pow_le_pow_left₀ bot_le (three_four z) 2) (le_add_self.trans le_add_self)
    _ ≤ ladyConstant * ((26 + ENNReal.ofReal M * 25) * X) * R ^ 2 + X := by
      rw [mul_pow]
      exact add_le_add (mul_le_mul_left hp _) le_rfl
    _ = C * X := by unfold C; ring

/-- The mixed estimate, uniform in the domain and time, with no
additional Sobolev or extension hypothesis. -/
theorem mixed_bound_unconditional :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {Ω : Set Plane} {v w : Flow} {G : Stress} {T ε : ℝ},
      far ⊆ Ω → (∀ t ≥ 0, sizeX Ω (v t) ≤ ENNReal.ofReal ε) →
      AEStronglyMeasurable (Function.uncurry w) (cylinder Ω 0 T) →
      MemLp (Function.uncurry G) 2 (cylinder Ω 0 T) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (w t) (G t)) →
      (∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (‖v t y‖ ^ 2 * ‖w t y‖ ^ 2) ∂dx Ω) ≤
        ENNReal.ofReal (B * ε ^ 2) * (strainEnergy Ω w G T + combinedMass Ω w T) := by
  obtain ⟨B,hB,hs⟩ := exists_weightedEmbedding
  exact ⟨B, hB, fun hfar hv hw hG hz => mixed_bound_of_weighted hs hfar hv hw hG hz⟩

end Localization
end Finn.Mixed
