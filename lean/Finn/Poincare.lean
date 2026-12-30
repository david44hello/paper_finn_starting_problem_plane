-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DiscBounds
import Finn.Compact

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Finn.Poincare

open Disc

/-! ## Lemma 9. From the centered Poincaré inequality to the distant disc

The two analytic inputs use the same weak gradient as `EnergyClass`.
The energy coefficient multiplies the squared norm. The spatial coefficient
multiplies the norm and depends only on the radius parameter R.
-/

/-- Squared L² norm of a spatial field on a set. -/
def mass (s : Set Plane) (u : Field) : ℝ≥0∞ :=
  ∫⁻ y in s, ENNReal.ofReal (‖u y‖ ^ 2)

/-- The gradient is a matrix with two vector columns. Its squared size
is the sum of their squared Euclidean norms. -/
def dirichlet (s : Set Plane) (G : Force) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (matrixSize (G y) ^ 2) ∂dx s

/-- Testing the equation with the solution. The gradient hypotheses
are precisely those of the witness provided by the energy class. -/
def EnergyBound (K : Set Plane) (E : ℝ) : Prop :=
  ∀ P : EnergyData, P.Valid K →
    let Ω := exterior K P.a
    ∀ G : Stress,
      MemLp (Function.uncurry G) 2 ((volume.restrict (Ioo 0 P.T)).prod (dx Ω)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ZeroTrace Ω (P.z t) (G t)) →
      (∫⁻ t in Ioo 0 P.T, dirichlet Ω (G t)) ≤ ENNReal.ofReal E * inputMass Ω P.z₀ P.f P.T

/-- Spatial Poincaré on B_(2R) for whole-plane H¹ fields. The usual
spatial average is one possible witness m. Both norms use the same disk. -/
def CenteredBound (A : ℝ → ℝ) : Prop :=
  ∀ R ≥ 4, ∀ (u : Field) (G : Force), ZeroTrace univ u G → ∃ m : Vec,
    mass (disk (2 * R)) (fun y => u y - m) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (A R) * dirichlet (disk (2 * R)) G ^ (1 / 2 : ℝ)

variable {Ω : Set Plane} {u : Field} {G : Force} {R : ℝ}

/-! ### Geometry -/

theorem disk_two_subset (hR : 4 ≤ R) : disk 2 ⊆ disk (2 * R) :=
  fun _ hy => lt_of_lt_of_le (show _ < (2 : ℝ) from hy) (by linarith)

theorem remoteDisk_subset (hR : 4 ≤ R) : remoteDisk R ⊆ disk (2 * R) := by
  intro y hy
  change Real.sqrt ((y.1 - 0) ^ 2 + (y.2 - R) ^ 2) < 1 at hy
  rw [sub_zero, Real.sqrt_lt' zero_lt_one] at hy
  apply (Real.sqrt_lt' (by linarith : 0 < 2 * R)).mpr
  nlinarith [sq_nonneg (y.2 - 2 * R), sq_nonneg y.1]

theorem volume_disk_two_le : volume (disk 2) ≤ 16 :=
  (Compact.volume_disk_le 2).trans (by norm_num)

/-- A square of side one lies inside the unit disk at every height. -/
theorem one_le_volume_remoteDisk (R : ℝ) : 1 ≤ volume (remoteDisk R) := by
  calc
    (1 : ℝ≥0∞) = volume (Icc (-1/2 : ℝ) (1/2) ×ˢ Icc (R - 1/2) (R + 1/2)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        show R + 1/2 - (R - 1/2) = 1 by ring]
      norm_num
    _ ≤ _ := by
      apply measure_mono
      rintro y ⟨⟨hx, hx'⟩, hl, hu⟩
      change Real.sqrt ((y.1 - 0) ^ 2 + (y.2 - R) ^ 2) < 1
      rw [sub_zero, Real.sqrt_lt' zero_lt_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),
        mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-! ### Zero extension -/

private theorem norm_sub_indicator {V : Type} [NormedAddCommGroup V]
    (hΩ : MeasurableSet Ω) {f g : Plane → V} (hf : Function.support f ⊆ Ω) :
    eLpNorm (f - Ω.indicator g) 2 volume = eLpNorm (f - g) 2 (dx Ω) := by
  rw [dx, ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet,
    indicator_sub', indicator_eq_self.mpr hf]

/-- The same smooth tests approximate both zero extensions. The supports
of the derivatives are contained in those of the tests. -/
theorem zeroTrace_indicator (hΩ : MeasurableSet Ω) (hu : ZeroTrace Ω u G) :
    ZeroTrace univ (Ω.indicator u) (Ω.indicator G) := by
  obtain ⟨hv, hG, f, hf, hvlim, hGlim⟩ := hu
  unfold ZeroTrace dx
  rw [Measure.restrict_univ]
  refine ⟨(memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hv,
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hG, f,
    fun n => ⟨(hf n).1, (hf n).2.1, subset_univ _⟩, ?_, ?_⟩
  · simp_rw [fun n => norm_sub_indicator (g := u) hΩ ((subset_tsupport _).trans (hf n).2.2)]
    exact hvlim
  · have hs (n : ℕ) : Function.support (grad (f n)) ⊆ Ω := by
      intro y hy
      by_contra hout
      apply hy
      funext i
      exact not_not.mp fun h => hout ((hf n).2.2 (tsupport_fderiv_apply_subset ℝ (axis i)
        (subset_tsupport (Dx i (f n)) h)))
    simp_rw [fun n => norm_sub_indicator (g := G) hΩ (hs n)]
    exact hGlim

theorem dirichlet_indicator_le (hΩ : MeasurableSet Ω) (s : Set Plane) :
    dirichlet s (Ω.indicator G) ≤ dirichlet Ω G := by
  unfold dirichlet dx
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
  rw [← lintegral_indicator hΩ]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ Ω <;> simp [hy, matrixSize]

/-! ### Comparing the spatial masses -/

/-- The squared norm on the near fluid region equals the mass of the
zero extension on the full disk, even when the body has positive area. -/
theorem local_eq (hΩ : MeasurableSet Ω) (hu : AEStronglyMeasurable u (dx Ω)) :
    eLpNorm u 2 (dx (near Ω)) ^ 2 = mass (disk 2) (Ω.indicator u) := by
  have hm : AEStronglyMeasurable (Ω.indicator u) (dx (disk 2)) :=
    ((aestronglyMeasurable_indicator_iff hΩ).mpr hu).restrict
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hm
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [dx, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet,
    Measure.restrict_restrict hΩ] at h
  refine h.trans ?_
  exact lintegral_congr fun y => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem mass_le (s : Set Plane) (u v : Field) (hv : AEStronglyMeasurable v volume) :
    mass s u ≤ 2 * (mass s (fun y => u y - v y) + mass s v) := by
  have hm : AEMeasurable (fun y => ENNReal.ofReal (‖v y‖ ^ 2)) (volume.restrict s) :=
    (hv.restrict.norm.aemeasurable.pow_const (2 : ℕ)).ennreal_ofReal
  unfold mass
  rw [← lintegral_add_right' _ hm, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun y => ?_
  have h : ‖u y‖ ≤ ‖u y - v y‖ + ‖v y‖ := by
    simpa using norm_add_le (u y - v y) (v y)
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le
  refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

/-- Control any spatial mean by sampling on B'. The lower area bound
removes the factor of volume on the constant term. -/
theorem mean_sq_le (hR : 4 ≤ R) (hu : AEStronglyMeasurable u volume) (m : Vec) :
    ENNReal.ofReal (‖m‖ ^ 2) ≤
      2 * (mass (disk (2 * R)) (fun y => u y - m) + mass (remoteDisk R) u) := by
  calc
    _ ≤ mass (remoteDisk R) (fun _ => m) := by
      rw [mass, setLIntegral_const]
      exact le_mul_of_one_le_right' (one_le_volume_remoteDisk R)
    _ ≤ _ := by
      refine (mass_le _ _ _ hu).trans (mul_le_mul_right (add_le_add ?_ le_rfl) _)
      unfold mass
      simp_rw [norm_sub_rev m]
      exact lintegral_mono_set (remoteDisk_subset hR)

/-- The only coefficient depending on R will come from the centered
term. The distant mass has the fixed coefficient 64. -/
theorem spatial_comparison (hR : 4 ≤ R) (hu : AEStronglyMeasurable u volume) (m : Vec) :
    mass (disk 2) u ≤
      66 * mass (disk (2 * R)) (fun y => u y - m) + 64 * mass (remoteDisk R) u := by
  let S := mass (disk (2 * R)) (fun y => u y - m)
  let J := mass (remoteDisk R) u
  calc
    _ ≤ 2 * (mass (disk 2) (fun y => u y - m) + mass (disk 2) (fun _ => m)) :=
      mass_le _ _ _ aestronglyMeasurable_const
    _ ≤ 2 * (S + 2 * (S + J) * 16) := by
      refine mul_le_mul_right (add_le_add (lintegral_mono_set (disk_two_subset hR)) ?_) _
      rw [mass, setLIntegral_const]
      exact mul_le_mul' (mean_sq_le hR hu m) volume_disk_two_le
    _ = 66 * S + 64 * J := by ring

/-! ### From individual slices to space-time -/

variable {A : ℝ → ℝ} {T : ℝ} {z : Flow}

/-- Apply the centered estimate only after extending through the body. -/
theorem slice_bound (hc : CenteredBound A) (hR : 4 ≤ R) (hΩ : MeasurableSet Ω)
    (hu : ZeroTrace Ω u G) :
    eLpNorm u 2 (dx (near Ω)) ^ 2 ≤
      (66 * ENNReal.ofReal (A R) ^ 2) * dirichlet Ω G +
        64 * mass (remoteDisk R) (Ω.indicator u) := by
  have hext := zeroTrace_indicator hΩ hu
  obtain ⟨m, hm⟩ := hc R hR _ _ hext
  rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
    mul_pow, ← ENNReal.rpow_two (_ ^ (2 : ℝ)⁻¹), ENNReal.rpow_inv_rpow (by norm_num)] at hm
  rw [local_eq hΩ hu.1.aestronglyMeasurable, mul_assoc]
  refine (spatial_comparison hR ((aestronglyMeasurable_indicator_iff hΩ).mpr
    hu.1.aestronglyMeasurable) m).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_right (hm.trans (mul_le_mul_right (dirichlet_indicator_le hΩ _) _)) _

/-- No measurable selection of the spatial means is required. Only the
gradient mass needs to be measurable to split the upper bound in time. -/
theorem time_bound (hc : CenteredBound A) (hR : 4 ≤ R) (hΩ : MeasurableSet Ω)
    {F : Stress} (hF : MemLp (Function.uncurry F) 2
      ((volume.restrict (Ioo 0 T)).prod (dx Ω)))
    (hz : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (z t) (F t)) :
    localMass Ω z T ≤
      (66 * ENNReal.ofReal (A R) ^ 2) * (∫⁻ t in Ioo 0 T, dirichlet Ω (F t)) +
        64 * remoteMass Ω z T R := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hi := Disc.integrable_matrixSize_sq hF
  have hm : AEMeasurable (fun t => dirichlet Ω (F t)) (volume.restrict (Ioo 0 T)) :=
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal.lintegral_prod_right'
  have hw : AEMeasurable (fun t => 66 * ENNReal.ofReal (A R) ^ 2 * dirichlet Ω (F t))
      (volume.restrict (Ioo 0 T)) := aemeasurable_const.mul hm
  rw [← lintegral_const_mul'' _ hm, remoteMass,
    ← lintegral_const_mul' 64 _ (by norm_num), ← lintegral_add_left' hw]
  exact lintegral_mono_ae (hz.mono fun _ ht => slice_bound hc hR hΩ ht)

private theorem sqrt_mul_sq {B : ℝ} (hB : 0 ≤ B) (x : ℝ≥0∞) :
    (ENNReal.ofReal (Real.sqrt B) * x ^ (1 / 2 : ℝ)) ^ 2 = ENNReal.ofReal B * x := by
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hB, one_div,
    ← ENNReal.rpow_two (x ^ (2 : ℝ)⁻¹), ENNReal.rpow_inv_rpow (by norm_num)]

/-- Pass to L² norms without any finiteness or nonvanishing assumptions. -/
theorem sqrt_bound {L I J : ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (h : L ≤ ENNReal.ofReal B * I + 64 * J) :
    L ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt B) * I ^ (1 / 2 : ℝ) +
      ENNReal.ofReal 8 * J ^ (1 / 2 : ℝ) := by
  rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
    add_sq', ← one_div, sqrt_mul_sq hB]
  refine h.trans (le_trans (add_le_add le_rfl ?_) le_self_add)
  rw [← show Real.sqrt 64 = 8 by norm_num, sqrt_mul_sq (by norm_num), ENNReal.ofReal_ofNat]

variable {K : Set Plane} {E : ℝ}

/-- Testing controls the time integral of the gradient. The coefficient
of the squared distant norm is independent of R and of the data. -/
theorem squared_bound (hK : Body K) (hE : 0 ≤ E) (he : EnergyBound K E)
    (hc : CenteredBound A) (hR : 4 ≤ R) (hA : 0 ≤ A R)
    {P : EnergyData} (hP : P.Valid K) :
    let Ω := exterior K P.a
    localMass Ω P.z P.T ≤
      ENNReal.ofReal (66 * A R ^ 2 * E) * inputMass Ω P.z₀ P.f P.T +
        64 * remoteMass Ω P.z P.T R := by
  have hs : Continuous (fun y : Plane => P.a • y) := by fun_prop
  have hΩ : MeasurableSet (exterior K P.a) :=
    (hK.2.2.1.image hs).isClosed.measurableSet.compl
  have hen := he P hP
  obtain ⟨_, _, _, _, _, ⟨_, _, F, hF, hz⟩, _⟩ := hP
  refine (time_bound hc hR hΩ hF hz).trans (add_le_add ?_ le_rfl)
  rw [ENNReal.ofReal_mul' hE, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 66),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hA, mul_assoc _ (ENNReal.ofReal E)]
  exact mul_le_mul_right (hen F hF hz) _

/-- The comparison used in Lemma 9, with a uniform coefficient 8 on B'. -/
theorem poincareEstimate (hK : Body K) (hE : 0 ≤ E) (he : EnergyBound K E)
    (hA : ∀ R ≥ 4, 0 ≤ A R) (hc : CenteredBound A) :
    Disc.PoincareEstimate K 8 (fun R => Real.sqrt (66 * A R ^ 2 * E)) := by
  intro P hP R hR
  exact sqrt_bound (by positivity) (squared_bound hK hE he hc hR (hA R hR) hP)

/-- Combine the comparison with the far-field decomposition to obtain
the space-time estimate, with no additional disc estimates assumed. -/
theorem spaceTimeEstimate {C : ℝ} (hK : Body K) (hC : 0 ≤ C)
    (hd : DiscBounds.Decomposition K C) (hE : 0 ≤ E) (he : EnergyBound K E)
    (hA : ∀ R ≥ 4, 0 ≤ A R) (hc : CenteredBound A) : SpaceTimeEstimate K :=
  DiscBounds.spaceTimeEstimate_of_decomposition hK hC hd (by norm_num)
    (fun _ _ => Real.sqrt_nonneg _) (poincareEstimate hK hE he hA hc)

end Finn.Poincare
