-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Perturbation
public import Finn.EnergyUniqueLady
import Finn.Rigidity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Mixed

/-! Section 6. The mixed term in the perturbation energy estimate. -/

/-- The classical squared H¹ to L³ estimate on the fixed disk, applied to
restrictions of whole-plane H¹ fields. Both terms on the right are local. -/
def Sobolev (B : ℝ) : Prop :=
  ∀ (u : Field) (D : Force), ZeroTrace univ u D →
    eLpNorm u 3 (dx (disk 2)) ^ 2 ≤ ENNReal.ofReal B *
      (Poincare.dirichlet (disk 2) D + eLpNorm u 2 (dx (disk 2)) ^ 2)

variable {Ω : Set Plane} {u z : Field} {D : Force} {B ε : ℝ}

private theorem near_le (Ω : Set Plane) : dx (near Ω) ≤ dx Ω :=
  Measure.restrict_mono_set _ inter_subset_left

/-- Even for arbitrary Ω the approximants live in a measurable subset.
Their L² limit vanishes off that subset almost everywhere in the fluid. -/
theorem supported_trace (hz : ZeroTrace Ω z D) :
    ∃ s ⊆ Ω, MeasurableSet s ∧ ZeroTrace s z D ∧ z =ᵐ[dx Ω] s.indicator z := by
  obtain ⟨h₁,h₂,f,hf,he,he'⟩ := hz
  let s := ⋃ n, tsupport (f n)
  have hs : s ⊆ Ω := iUnion_subset fun n => (hf n).2.2
  have hm : MeasurableSet s := MeasurableSet.iUnion fun _ => (isClosed_tsupport _).measurableSet
  have hμ : dx s ≤ dx Ω := Measure.restrict_mono_set _ hs
  refine ⟨s, hs, hm, ⟨h₁.mono_measure hμ, h₂.mono_measure hμ, f,
    fun n => ⟨(hf n).1, (hf n).2.1, subset_iUnion (fun k => tsupport (f k)) n⟩,
    tendsto_const_nhds.squeeze he (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hμ),
    tendsto_const_nhds.squeeze he' (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hμ)⟩, ?_⟩
  obtain ⟨n, _, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero he).exists_seq_tendsto_ae
  filter_upwards [hae] with x hx
  by_cases h : x ∈ s
  · exact (indicator_of_mem h z).symm
  rw [indicator_of_notMem h]
  apply tendsto_nhds_unique hx
  have heq (k : ℕ) : f (n k) x = 0 := by
    by_contra hne
    exact h (mem_iUnion.mpr ⟨n k, subset_tsupport _ hne⟩)
  simpa only [heq] using (tendsto_const_nhds (x := (0 : Vec)) (f := atTop (α := ℕ)))

/-- Zero extension costs no gradient mass. Only the fluid portion of
the disk contributes to the L² term. -/
theorem near_sobolev (hs : Sobolev B) (hz : ZeroTrace Ω z D) :
    eLpNorm z 3 (dx (near Ω)) ^ 2 ≤ ENNReal.ofReal B *
      (Poincare.dirichlet Ω D + eLpNorm z 2 (dx (near Ω)) ^ 2) := by
  obtain ⟨s,hsub,hm,hz',he⟩ := supported_trace hz
  have heq (p : ℝ≥0∞) :
      eLpNorm z p (dx (near Ω)) = eLpNorm (s.indicator z) p (dx (disk 2)) := by
    rw [eLpNorm_congr_ae (ae_mono (near_le Ω) he), dx, dx,
      eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
      Measure.restrict_restrict hm, Measure.restrict_restrict hm, near, ← inter_assoc,
      inter_eq_left.mpr hsub]
    rfl
  rw [heq 3, heq 2]
  refine (hs _ _ (Poincare.zeroTrace_indicator hm hz')).trans
    (mul_le_mul_right (add_le_add ?_ le_rfl) _)
  exact (Poincare.dirichlet_indicator_le hm _).trans (lintegral_mono_set hsub)

private theorem sq_le {a : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal ε) :
    a ^ 2 ≤ ENNReal.ofReal (ε ^ 2) := by
  have h := ha.trans (ENNReal.ofReal_le_ofReal (le_abs_self ε))
  simpa only [← ENNReal.ofReal_pow (abs_nonneg ε), sq_abs] using
    pow_le_pow_left₀ bot_le h 2

/-- Hölder on the near fluid region, with exponents 6 and 3. The scalar
measurability needed here follows from finiteness of the first X summand. -/
theorem near_bound (hu : sizeX Ω u ≤ ENNReal.ofReal ε)
    (hz : AEStronglyMeasurable z (dx Ω)) :
    (∫⁻ y, ENNReal.ofReal (‖u y‖ ^ 2 * ‖z y‖ ^ 2) ∂dx (near Ω)) ≤
      ENNReal.ofReal (ε ^ 2) * eLpNorm z 3 (dx (near Ω)) ^ 2 := by
  let a := fun y => ‖u y‖
  let b := fun y => ‖z y‖
  have ha : eLpNorm a 6 (dx (near Ω)) ≤ ENNReal.ofReal ε := le_self_add.trans hu
  have ham : MemLp a 6 (dx (near Ω)) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (ha.trans_lt ENNReal.ofReal_lt_top)
  have hzm := hz.mono_measure (near_le Ω)
  have hm : AEStronglyMeasurable (a * b) (dx (near Ω)) :=
    ham.aestronglyMeasurable.mul hzm.norm
  have : ENNReal.HolderTriple 6 3 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hh : eLpNorm (a * b) 2 (dx (near Ω)) ≤
      eLpNorm a 6 (dx (near Ω)) * eLpNorm b 3 (dx (near Ω)) :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := a) (f := b) (by norm_num : (0:ℝ≥0∞) < 2)
  calc
    _ = eLpNorm (a * b) 2 (dx (near Ω)) ^ 2 := by
      rw [EnergyUnique.norm_two_sq hm]
      refine lintegral_congr fun y => ?_
      simp only [Pi.mul_apply, a, b, ← mul_pow, ENNReal.ofReal_pow (by positivity :
        0 ≤ ‖u y‖ * ‖z y‖), Real.eNorm_eq_ofReal (by positivity : 0 ≤ ‖u y‖ * ‖z y‖)]
    _ ≤ _ := by
      refine (pow_le_pow_left₀ bot_le hh 2).trans ?_
      rw [mul_pow, show eLpNorm b 3 (dx (near Ω)) = _ from eLpNorm_norm z hzm]
      exact mul_le_mul_left (sq_le ha) _

/-- On the wake the weighted essential supremum pays for both factors
of the inverse weight, with constant one. -/
theorem far_bound (hu : sizeX Ω u ≤ ENNReal.ofReal ε) (z : Field) :
    (∫⁻ y in far, ENNReal.ofReal (‖u y‖ ^ 2 * ‖z y‖ ^ 2)) ≤
      ENNReal.ofReal (ε ^ 2) *
        ∫⁻ y in far, ENNReal.ofReal ((wake y ^ 2)⁻¹ * ‖z y‖ ^ 2) := by
  have hs : eLpNormEssSup (fun y => wake y * ‖u y‖) (dx far) ≤ ENNReal.ofReal ε :=
    eLpNormEssSup_le_eLpNorm_top.trans (le_add_self.trans hu)
  have hm : MeasurableSet far := measurableSet_le measurable_const (by unfold radius; fun_prop)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hm,
    eNorm_ae_le_eLpNormEssSup (fun y => wake y * ‖u y‖) (dx far)] with y hy hb
  have hw : 0 < wake y := zero_lt_one.trans_le (Far.one_le_wake hy)
  have he : ‖u y‖ ^ 2 * ‖z y‖ ^ 2 =
      (wake y * ‖u y‖) ^ 2 * ((wake y ^ 2)⁻¹ * ‖z y‖ ^ 2) := by
    rw [mul_pow, mul_comm (wake y ^ 2), mul_assoc, mul_inv_cancel_left₀ (by positivity)]
  rw [he, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity),
    ← Real.eNorm_eq_ofReal (by positivity)]
  exact mul_le_mul_left (sq_le (hb.trans hs)) _

/-- Inverse-square wake mass on one slice. -/
def wakeSlice (z : Field) : ℝ≥0∞ :=
  ∫⁻ y in far, ENNReal.ofReal ((wake y ^ 2)⁻¹ * ‖z y‖ ^ 2)

/-- The weighted version of the local embedding allows the cost of
localization on a fixed larger set to be paid out of the wake mass. -/
def WeightedEmbedding (B : ℝ) : Prop :=
  ∀ {Ω : Set Plane} {z : Field} {D : Force}, ZeroTrace Ω z D →
    eLpNorm z 3 (dx (near Ω)) ^ 2 + wakeSlice z ≤
      ENNReal.ofReal B * (Poincare.dirichlet Ω D + (eLpNorm z 2 (dx (near Ω)) ^ 2 + wakeSlice z))

theorem Sobolev.weighted (hs : Sobolev B) (hB : 1 ≤ B) : WeightedEmbedding B := by
  intro Ω z D hz
  rw [← add_assoc, mul_add]
  refine add_le_add (near_sobolev hs hz) (le_mul_of_one_le_left' ?_)
  simpa using ENNReal.ofReal_le_ofReal hB

/-- One spatial slice of the mixed term. No value of the background
field inside the body appears in either bound. -/
theorem mixed_slice_of_weighted (hs : WeightedEmbedding B)
    (hu : sizeX Ω u ≤ ENNReal.ofReal ε) (hz : ZeroTrace Ω z D) :
    (∫⁻ y, ENNReal.ofReal (‖u y‖ ^ 2 * ‖z y‖ ^ 2) ∂dx Ω) ≤
      ENNReal.ofReal (B * ε ^ 2) * (Poincare.dirichlet Ω D +
        (eLpNorm z 2 (dx (near Ω)) ^ 2 +
          ∫⁻ y in far, ENNReal.ofReal ((wake y ^ 2)⁻¹ * ‖z y‖ ^ 2))) := by
  have hsub : Ω ⊆ near Ω ∪ far := by
    intro y hy
    rcases lt_or_ge (radius y) 2 with hl|hr
    · exact Or.inl ⟨hy,hl⟩
    · exact Or.inr hr
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  refine (add_le_add (near_bound hu hz.1.aestronglyMeasurable) (far_bound hu z)).trans ?_
  rw [← mul_add, mul_comm B, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  exact mul_le_mul_right (hs hz) _

theorem mixed_slice (hs : Sobolev B) (hB : 1 ≤ B)
    (hu : sizeX Ω u ≤ ENNReal.ofReal ε) (hz : ZeroTrace Ω z D) :
    (∫⁻ y, ENNReal.ofReal (‖u y‖ ^ 2 * ‖z y‖ ^ 2) ∂dx Ω) ≤
      ENNReal.ofReal (B * ε ^ 2) * (Poincare.dirichlet Ω D +
        (eLpNorm z 2 (dx (near Ω)) ^ 2 +
          ∫⁻ y in far, ENNReal.ofReal ((wake y ^ 2)⁻¹ * ‖z y‖ ^ 2))) :=
  mixed_slice_of_weighted (hs.weighted hB) hu hz

variable {v w : Flow} {G : Stress} {T : ℝ}

/-- The spatial embedding and the two summands of the X norm suffice. -/
theorem mixed_bound_of_weighted (hs : WeightedEmbedding B) (hfar : far ⊆ Ω)
    (hv : ∀ t ≥ 0, sizeX Ω (v t) ≤ ENNReal.ofReal ε)
    (hw : AEStronglyMeasurable (Function.uncurry w) ((volume.restrict (Ioo 0 T)).prod (dx Ω)))
    (hG : MemLp (Function.uncurry G) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω)))
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (w t) (G t)) :
    (∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (‖v t y‖ ^ 2 * ‖w t y‖ ^ 2) ∂dx Ω) ≤
      ENNReal.ofReal (B * ε ^ 2) * (strainEnergy Ω w G T + combinedMass Ω w T) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hg : AEMeasurable (fun t => Poincare.dirichlet Ω (G t)) (volume.restrict (Ioo 0 T)) :=
    (Disc.integrable_matrixSize_sq hG).aestronglyMeasurable.aemeasurable.ennreal_ofReal.lintegral_prod_right'
  have hwm : AEStronglyMeasurable (Function.uncurry w)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict far)) :=
    hw.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono_set _ hfar))
  have hwt : Measurable (fun y => (wake y ^ 2)⁻¹) := by unfold wake; fun_prop
  have hj : AEMeasurable
      (fun t => ∫⁻ y in far, ENNReal.ofReal ((wake y ^ 2)⁻¹ * ‖w t y‖ ^ 2))
      (volume.restrict (Ioo 0 T)) :=
    ((hwt.comp measurable_snd).aemeasurable.mul
      (hwm.norm.aemeasurable.pow_const (2 : ℕ))).ennreal_ofReal.lintegral_prod_right'
  suffices h : _ ≤ ENNReal.ofReal (B * ε ^ 2) *
      ((∫⁻ t in Ioo 0 T, Poincare.dirichlet Ω (G t)) + combinedMass Ω w T) from
    h.trans (mul_le_mul_right (add_le_add le_add_self le_rfl) _)
  rw [combinedMass, localMass, wakeMass, ← lintegral_add_right' _ hj, ← lintegral_add_left' hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  exact mixed_slice_of_weighted hs (hv t ht'.1.le) ht

/-- Section 6, bounded energy. The constant is the squared Sobolev
constant enlarged to at least one. The estimate needs neither weak
continuity nor a bound on the kinetic energy supremum. -/
theorem mixed_bound (hs : Sobolev B) (hB : 1 ≤ B) (hfar : far ⊆ Ω)
    (hv : ∀ t ≥ 0, sizeX Ω (v t) ≤ ENNReal.ofReal ε)
    (hw : AEStronglyMeasurable (Function.uncurry w) ((volume.restrict (Ioo 0 T)).prod (dx Ω)))
    (hG : MemLp (Function.uncurry G) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω)))
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (w t) (G t)) :
    (∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (‖v t y‖ ^ 2 * ‖w t y‖ ^ 2) ∂dx Ω) ≤
      ENNReal.ofReal (B * ε ^ 2) * (strainEnergy Ω w G T + combinedMass Ω w T) :=
  mixed_bound_of_weighted (hs.weighted hB) hfar hv hw hG hz

/-- Frobenius norm of the three tensors in the perturbation equation.
The coefficient is the squared length of (2,1). -/
theorem nonlinearStress_sq (v w : Flow) (t : ℝ) (y : Plane) :
    matrixSize (nonlinearStress v w t y) ^ 2 ≤
      5 * (‖v t y‖ ^ 2 * ‖w t y‖ ^ 2 + ‖w t y‖ ^ 4) := by
  have he : nonlinearStress v w t y =
      -((tensor (v t) (w t) y + tensor (w t) (v t) y) + tensor (w t) (w t) y) := by
    simp only [nonlinearStress, Pi.sub_apply, Pi.neg_apply]
    abel
  have hn (A : Tensor) : matrixSize (-A) = matrixSize A := by simp [matrixSize]
  have h : matrixSize (nonlinearStress v w t y) ≤
      (‖v t y‖ * ‖w t y‖ + ‖w t y‖ * ‖v t y‖) + ‖w t y‖ * ‖w t y‖ := by
    rw [he, hn, ← matrixSize_tensor, ← matrixSize_tensor, ← matrixSize_tensor]
    exact (Rigidity.matrixSize_add_le _ _).trans
      (add_le_add (Rigidity.matrixSize_add_le _ _) le_rfl)
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (‖v t y‖ * ‖w t y‖ - 2 * ‖w t y‖ ^ 2)]

private theorem nonlinearStress_slice (v w : Flow) (t : ℝ)
    (hw : AEStronglyMeasurable (w t) (dx Ω)) :
    (∫⁻ y, ENNReal.ofReal (matrixSize (nonlinearStress v w t y) ^ 2) ∂dx Ω) ≤
      5 * ((∫⁻ y, ENNReal.ofReal (‖v t y‖ ^ 2 * ‖w t y‖ ^ 2) ∂dx Ω) +
        ∫⁻ y, ‖w t y‖ₑ ^ 4 ∂dx Ω) := by
  rw [← lintegral_add_right' _ (hw.eNorm.pow_const (4 : ℕ)),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun y => (ENNReal.ofReal_le_ofReal (nonlinearStress_sq v w t y)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

/-- The stress mass in the forcing term of Lemma 9, before using
Ladyzhenskaya. Only the perturbation needs joint measurability. -/
theorem nonlinearStress_bound (v : Flow)
    (hw : AEStronglyMeasurable (Function.uncurry w) ((volume.restrict (Ioo 0 T)).prod (dx Ω))) :
    (∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (matrixSize (nonlinearStress v w t y) ^ 2) ∂dx Ω) ≤
      5 * ((∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (‖v t y‖ ^ 2 * ‖w t y‖ ^ 2) ∂dx Ω) +
        ∫⁻ t in Ioo 0 T, eLpNorm (w t) 4 (dx Ω) ^ 4) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h4 : (∫⁻ t in Ioo 0 T, eLpNorm (w t) 4 (dx Ω) ^ 4) =
      ∫⁻ t in Ioo 0 T, ∫⁻ y, ‖w t y‖ₑ ^ 4 ∂dx Ω :=
    lintegral_congr_ae (hw.prodMk_left.mono fun _ h => EnergyUnique.norm_four_pow h)
  have hm : AEMeasurable (fun t => ∫⁻ y, ‖w t y‖ₑ ^ 4 ∂dx Ω) (volume.restrict (Ioo 0 T)) :=
    (hw.eNorm.pow_const (4 : ℕ)).lintegral_prod_right'
  rw [h4, ← lintegral_add_right' _ hm, ← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_mono_ae (hw.prodMk_left.mono fun t h => nonlinearStress_slice v w t h)

end Finn.Mixed
