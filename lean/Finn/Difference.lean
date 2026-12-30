-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Rigidity
public import Finn.Window

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Finn.Difference

/-! ## Subtraction of the two entire flows in Section 5

At unit drive the common lift cancels in (9). We work with representatives
and only require the operator identities almost everywhere in the fluid.
-/

variable {K Ω : Set Plane} {T : Evolution} {E : Field} {a : ℝ}

private theorem smooth_Dx {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Plane → V} (hf : SmoothTest Ω f) (i : Fin 2) : SmoothTest Ω (Dx i f) := by
  refine ⟨?_, hf.2.1.fderiv_apply ℝ (axis i), (tsupport_fderiv_apply_subset ℝ (axis i)).trans hf.2.2⟩
  exact (hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem smooth_memLp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Plane → V} {U : Set Plane} (hf : SmoothTest U f) (p : ℝ≥0∞) :
    MemLp f p (dx Ω) :=
  (show MemLp f p volume from hf.1.continuous.memLp_of_hasCompactSupport hf.2.1).restrict Ω

private theorem lift_smooth (hE : Lift E) : SmoothTest univ E :=
  ⟨hE.1, hE.2.1, subset_univ _⟩

theorem lift_source_memLp (hE : Lift E) (p : ℝ≥0∞) :
    MemLp (Dx 0 E - lap E) p (dx Ω) := by
  have he := lift_smooth hE
  refine (smooth_memLp (smooth_Dx he 0) p).sub ?_
  exact memLp_finsetSum _ fun i _ => smooth_memLp (smooth_Dx (smooth_Dx he i) i) p

private theorem conjugate : ENNReal.HolderTriple 4 (4/3) 1 := by
  apply ENNReal.HolderTriple.of_toReal
  constructor <;> norm_num

/-- Spatial integrability for the whole-plane gradient tests used in the normal trace. -/
theorem integrable_gradient {u : Field} (hu : MemLp u 4 (dx Ω))
    {φ : Plane → ℝ} (hφ : SmoothTest univ φ) :
    Integrable (fun y => ∑ i, u y i * Dx i φ y) (dx Ω) := by
  have := conjugate
  refine integrable_finsetSum _ fun i _ => ?_
  exact (hu.eval_piLp i).integrable_mul (smooth_memLp (smooth_Dx hφ i) (4/3))

theorem solenoidal_sub {u v : Field} (hu : MemLp u 4 (dx Ω)) (hv : MemLp v 4 (dx Ω))
    (hU : Solenoidal Ω u) (hV : Solenoidal Ω v) : Solenoidal Ω (u - v) := by
  intro φ hφ
  simp only [Pi.sub_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [integral_sub (integrable_gradient hu hφ) (integrable_gradient hv hφ), hU φ hφ, hV φ hφ,
    sub_zero]

/-- Spatial integrability for the L⁴ duality, including the compact tests in (9). -/
theorem integrable_pairing {u φ : Field} (hu : MemLp u 4 (dx Ω)) (hφ : MemLp φ (4/3) (dx Ω)) :
    Integrable (fun y => inner ℝ (u y) (φ y)) (dx Ω) := by
  have := conjugate
  refine (hu.norm.integrable_mul hφ.norm).mono'
    (hu.aestronglyMeasurable.inner hφ.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y => norm_inner_le_norm (u y) (φ y)

theorem pairing_sub {u v w φ : Field} (hu : MemLp u 4 (dx Ω)) (hv : MemLp v 4 (dx Ω))
    (hφ : MemLp φ (4/3) (dx Ω)) (hw : w =ᵐ[dx Ω] u - v) :
    pairing Ω w φ = pairing Ω u φ - pairing Ω v φ := by
  unfold pairing
  rw [← integral_sub (integrable_pairing hu hφ) (integrable_pairing hv hφ)]
  apply integral_congr_ae
  filter_upwards [hw] with y hy
  rw [hy, Pi.sub_apply, inner_sub_left]

/-- The signed tensor at each time is in the L² domain of the divergence operator. -/
theorem stress_memLp {u : Field} (hu : MemLp u 4 (dx Ω)) :
    MemLp (-tensor u u) 2 (dx Ω) := by
  have : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  exact (MemLp.of_eval fun i => (hu.eval_piLp i).smul hu).neg

private theorem zSlice_add_le (Ω : Set Plane) (f g : Plane → ℝ) :
    zSlice Ω (f + g) ≤ zSlice Ω f + zSlice Ω g := by
  have h : (fun y => wake y ^ 2 * (f + g) y) =
      (fun y => wake y ^ 2 * f y) + (fun y => wake y ^ 2 * g y) :=
    funext fun _ => mul_add _ _ _
  unfold zSlice
  rw [h, add_add_add_comm]
  exact add_le_add (eLpNorm_add_le (by norm_num)) (eLpNorm_add_le le_top)

/-- This triangle bound needs no X bound on the velocities. -/
theorem sizeZ_sub_le (Ω : Set Plane) {F G : Force}
    (hF : AEStronglyMeasurable F volume) (hG : AEStronglyMeasurable G volume) :
    sizeZ Ω (F - G) ≤ sizeZ Ω F + sizeZ Ω G := by
  have hc : Continuous matrixSize := by unfold matrixSize; fun_prop
  refine le_trans (b := zSlice Ω ((fun y => matrixSize (F y)) + (fun y => matrixSize (G y))))
    (zSlice_mono_ae Ω (hc.comp_aestronglyMeasurable (hF.sub hG)) ?_) (zSlice_add_le Ω _ _)
  refine Eventually.of_forall fun y => ?_
  change |matrixSize (F y - G y)| ≤ matrixSize (F y) + matrixSize (G y)
  simp only [Rigidity.matrixSize_eq_norm, WithLp.toLp_sub, abs_norm]
  exact norm_sub_le _ _

/-- Linearity needed at a single positive time separation, on the actual input spaces.
Only the value at zero is used for the projected operator. -/
structure Subtractive (Ω : Set Plane) (T : Evolution) (a t s : ℝ) : Prop where
  forward_sub : ∀ {u v : Field}, MemLp u 4 (dx Ω) → MemLp v 4 (dx Ω) →
    Solenoidal Ω u → Solenoidal Ω v →
    T.forward a unitDrive t s (u - v) =ᵐ[dx Ω]
      T.forward a unitDrive t s u - T.forward a unitDrive t s v
  divergence_sub : ∀ {F G : Force}, MemLp F 2 (dx Ω) → MemLp G 2 (dx Ω) →
    T.divergence a unitDrive t s (F - G) =ᵐ[dx Ω]
      T.divergence a unitDrive t s F - T.divergence a unitDrive t s G
  projected_zero : T.projected a unitDrive t s 0 =ᵐ[dx Ω] 0

/-- The three mapping properties justify the Bochner pairings in the mild equation.
No estimates in time or identities for solutions enter these hypotheses. -/
structure Operators (Ω : Set Plane) (T : Evolution) (a t s : ℝ) : Prop
    extends Subtractive Ω T a t s where
  forward : ∀ {u : Field}, MemLp u 4 (dx Ω) → Solenoidal Ω u →
    MemLp (T.forward a unitDrive t s u) 4 (dx Ω)
  divergence : ∀ {F : Force}, MemLp F 2 (dx Ω) →
    MemLp (T.divergence a unitDrive t s F) 4 (dx Ω)
  projected : ∀ {f : Field}, MemLp f 4 (dx Ω) →
    MemLp (T.projected a unitDrive t s f) 4 (dx Ω)

variable {s t : ℝ}

theorem Operators.pair_forward (h : Operators Ω T a t s) {u v φ : Field}
    (hu : MemLp u 4 (dx Ω)) (hv : MemLp v 4 (dx Ω))
    (hU : Solenoidal Ω u) (hV : Solenoidal Ω v) (hφ : SmoothTest Ω φ) :
    pairing Ω (T.forward a unitDrive t s (u - v)) φ =
      pairing Ω (T.forward a unitDrive t s u) φ - pairing Ω (T.forward a unitDrive t s v) φ :=
  pairing_sub (h.forward hu hU) (h.forward hv hV) (smooth_memLp hφ _) (h.forward_sub hu hv hU hV)

theorem Operators.pair_source (h : Operators Ω T a t s) {F G : Force} {f φ : Field}
    (hF : MemLp F 2 (dx Ω)) (hG : MemLp G 2 (dx Ω))
    (hf : MemLp f 4 (dx Ω)) (hφ : SmoothTest Ω φ) :
    let D := T.divergence a unitDrive t s
    let P := T.projected a unitDrive t s
    pairing Ω (D (F - G) + P 0) φ =
      pairing Ω (D F + P f) φ - pairing Ω (D G + P f) φ := by
  refine pairing_sub ((h.divergence hF).add (h.projected hf))
    ((h.divergence hG).add (h.projected hf)) (smooth_memLp hφ _) ?_
  filter_upwards [h.divergence_sub hF hG, h.projected_zero] with y hy hz
  simp only [Pi.add_apply, hy, hz, Pi.zero_apply, Pi.sub_apply, add_zero, add_sub_add_right_eq_sub]

private theorem unit_apply (r : ℝ) : unitDrive r = 1 := rfl

private theorem unit_measure : unitDrive.measure = 0 :=
  StieltjesFunction.measure_const (R := ℝ) 1

private theorem stress_measurable {u : Field} (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (-tensor u u) volume := by
  have hc : Continuous (fun w : Vec => fun i : Fin 2 => w i • w) := by fun_prop
  exact (hc.comp_aestronglyMeasurable hu).neg

/-- Subtract (9) at unit drive. The time integrals are those of the given two
trajectories. The identities between their integrands only need positive lag. -/
theorem duhamel_sub {u v : Flow} {F G : Stress}
    (hT : ∀ s t, s < t → Operators (exterior K a) T a t s)
    (hE : Lift E)
    (hu : ∀ r, MemLp (u r + E) 4 (dx (exterior K a)))
    (hv : ∀ r, MemLp (v r + E) 4 (dx (exterior K a)))
    (hU : ∀ r, Solenoidal (exterior K a) (u r + E))
    (hV : ∀ r, Solenoidal (exterior K a) (v r + E))
    (hF : ∀ r, MemLp (F r) 2 (dx (exterior K a)))
    (hG : ∀ r, MemLp (G r) 2 (dx (exterior K a)))
    (hD : (whole a unitDrive u F 1).Duhamel K T E)
    (hD' : (whole a unitDrive v G 1).Duhamel K T E) :
    (whole a unitDrive (u - v) (F - G) 0).Duhamel K T E := by
  intro s hs t ht hst φ hφ
  obtain ⟨hf, -, heq⟩ := hD s hs t ht hst φ hφ
  obtain ⟨hg, -, heq'⟩ := hD' s hs t ht hst φ hφ
  simp only [Trajectory.z, whole, unit_apply, one_pow, mul_one, one_smul, zero_smul, sub_zero,
    unit_measure, Measure.restrict_zero, integral_zero_measure, add_zero, Pi.sub_apply]
    at hf hg heq heq' ⊢
  let L := fun w => pairing (exterior K a) w φ
  let D := T.divergence a unitDrive t
  let P := T.projected a unitDrive t
  let f := fun (H : Stress) r => L (D r (H r) + P r (Dx 0 E - lap E))
  let d := fun r => L (D r (F r - G r) + P r 0)
  have hd : d =ᵐ[volume.restrict (Ioo s t)] f F - f G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hT r t hr.2).pair_source (hF r) (hG r) (lift_source_memLp hE 4) hφ
  refine ⟨(Integrable.sub hf hg).congr hd.symm, ?_, ?_⟩
  · simp only [IntegrableOn, Measure.restrict_zero, integrable_zero_measure]
  · have ht' := pairing_sub (hu t) (hv t) (smooth_memLp hφ _) (EventuallyEq.rfl)
    have hs' := (hT s t hst).pair_forward (hu s) (hv s) (hU s) (hV s) hφ
    rw [add_sub_add_right_eq_sub] at ht' hs'
    rw [ht', hs', integral_congr_ae hd, integral_sub' hf hg, heq, heq']
    abel

private theorem velocity_memLp {u : Flow}
    (hu : (⨆ t ∈ (univ : Set ℝ), eLpNorm (u t) 4 (dx Ω)) < ⊤) (t : ℝ) :
    MemLp (u t) 4 (dx Ω) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4 : ℝ≥0∞) ≠ 0)]
  exact (le_iSup₂_of_le t (mem_univ t) le_rfl).trans_lt hu

/-- The difference of two entire flows solves the linear problem with zero
boundary amplitude and the difference of the two signed tensor stresses.
Neither smallness nor any bound in X is required. -/
theorem differenceLaw (hE : Lift E)
    (hT : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t, s < t → Operators (exterior K a) T a t s) :
    DifferenceLaw K T E := by
  rintro a u v ⟨⟨ha, -, -, hu, hF, hU, hu4, hZ, hD⟩, hmu⟩
    ⟨⟨-, -, -, hv, hG, hV, hv4, hZ', hD'⟩, hmv⟩
  simp only [whole, Trajectory.z, unit_apply, mul_one, one_smul, mem_univ, forall_const]
    at hU hV
  have he : MemLp E 4 (dx (exterior K a)) := smooth_memLp (lift_smooth hE) 4
  have hz (r : ℝ) := (velocity_memLp hu4 r).add he
  have hz' (r : ℝ) := (velocity_memLp hv4 r).add he
  refine ⟨ha, ⟨le_rfl, zero_le_one⟩, ⟨Or.inl rfl, Or.inl unit_apply⟩,
    hu.sub hv, hF.sub hG, ?_, ?_, ?_, ?_⟩
  · intro r _
    have h := solenoidal_sub (hz r) (hz' r) (hU r) (hV r)
    rw [add_sub_add_right_eq_sub] at h
    simpa only [Trajectory.z, whole, zero_mul, zero_smul, add_zero, Pi.sub_apply] using h
  · refine lt_of_le_of_lt (iSup₂_le fun r hr => ?_) (ENNReal.add_lt_top.mpr ⟨hu4, hv4⟩)
    refine (eLpNorm_sub_le (by norm_num : 1 ≤ (4 : ℝ≥0∞))).trans (add_le_add ?_ ?_)
    · exact le_iSup₂_of_le r hr le_rfl
    · exact le_iSup₂_of_le r hr le_rfl
  · refine lt_of_le_of_lt (iSup₂_le fun r hr => ?_) (ENNReal.add_lt_top.mpr ⟨hZ, hZ'⟩)
    refine (sizeZ_sub_le _ (stress_measurable (hmu r))
      (stress_measurable (hmv r))).trans (add_le_add ?_ ?_)
    · exact le_iSup₂_of_le r hr le_rfl
    · exact le_iSup₂_of_le r hr le_rfl
  · exact duhamel_sub (hT a ha) hE hz hz' hU hV (fun r => stress_memLp (velocity_memLp hu4 r))
      (fun r => stress_memLp (velocity_memLp hv4 r)) hD hD'

/-! ## Obtaining the mapping properties from Lemma 2 -/

open Finn.Window

variable {P : Projection}

private theorem unit_speed : MeasurableSpeed unitDrive :=
  ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

private theorem forward_memLp (hw : Finn.Window K T)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hst : s < t) {u : Field}
    (hu : MemLp u 4 (dx (exterior K a))) (hs : Solenoidal (exterior K a) u) :
    MemLp (T.forward a unitDrive t s u) 4 (dx (exterior K a)) := by
  obtain ⟨C, -, h⟩ := hw (t-s) (sub_pos.mpr hst) 4 (by norm_num) 4 (by norm_num)
  have h' := (h a ha unitDrive unit_speed s t ⟨sub_pos.mpr hst, le_rfl⟩).1
  rw [ENNReal.ofReal_ofNat] at h'
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4 : ℝ≥0∞) ≠ 0)).mpr
    ((h' u hu hs).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top))

private theorem divergence_memLp (hw : Finn.Window K T)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hst : s < t) {F : Force}
    (hF : MemLp F 2 (dx (exterior K a))) :
    MemLp (T.divergence a unitDrive t s F) 4 (dx (exterior K a)) := by
  obtain ⟨C, -, h⟩ := hw (t-s) (sub_pos.mpr hst) 2 (by norm_num) 4 (by norm_num)
  have h' := (h a ha unitDrive unit_speed s t ⟨sub_pos.mpr hst, le_rfl⟩).2 le_rfl
  rw [ENNReal.ofReal_ofNat] at h'
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4 : ℝ≥0∞) ≠ 0)).mpr
    ((h' F hF).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (matrix_memLp hF).eLpNorm_lt_top))

/-- Lemma 2 supplies both forward and divergence mapping properties. -/
theorem differenceLaw_of_window (hE : Lift E) (hw : Finn.Window K T)
    (hsub : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t, s < t → Subtractive (exterior K a) T a t s)
    (hp : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t, s < t → ∀ {f : Field},
      MemLp f 4 (dx (exterior K a)) → MemLp (T.projected a unitDrive t s f) 4 (dx (exterior K a))) :
    DifferenceLaw K T E := by
  refine differenceLaw hE fun a ha s t hst => ?_
  exact ⟨hsub a ha s t hst, forward_memLp hw ha hst, divergence_memLp hw ha hst, hp a ha s t hst⟩

/-! ## Recovering subtraction from the adjoint identities of Lemma 2 -/

private theorem dual_four : ENNReal.ofReal (Real.conjExponent 4) = 4/3 := by
  rw [Real.conjExponent, show (4:ℝ) - 1 = 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Equality of all L⁴ dual pairings detects equality of the representatives a.e. -/
private theorem ae_sub_of_pairing {w u v : Field} (hw : MemLp w 4 (dx Ω))
    (hu : MemLp u 4 (dx Ω)) (hv : MemLp v 4 (dx Ω))
    (htest : ∀ g, MemLp g (4/3) (dx Ω) →
      pairing Ω w g = pairing Ω u g - pairing Ω v g) :
    w =ᵐ[dx Ω] u - v := by
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have h0 : eLpNorm (w - (u - v)) (ENNReal.ofReal 4) (dx Ω) ≤ 0 := by
    apply norm_le_of_test (Real.HolderConjugate.conjExponent (by norm_num : (1:ℝ) < 4))
      (hw.sub (hu.sub hv)).aestronglyMeasurable
    intro g hg _
    rw [dual_four] at hg
    change ‖pairing Ω (w - (u - v)) g‖ₑ ≤ _
    rw [pairing_sub hw (hu.sub hv) hg EventuallyEq.rfl, htest g hg,
      pairing_sub hu hv hg EventuallyEq.rfl, sub_self, eNorm_zero, zero_mul]
  have hz := (eLpNorm_eq_zero_iff (by norm_num : ENNReal.ofReal 4 ≠ 0)).mp
    (nonpos_iff_eq_zero.mp h0)
  filter_upwards [hz] with y hy
  exact sub_eq_zero.mp hy

private theorem integrable_stress_test {F : Force} {w : Field} (hF : MemLp F 2 (dx Ω))
    (hw : tensorNorm Ω (grad w) 2 < ⊤) :
    Integrable (fun y => pair (F y) (grad w y)) (dx Ω) := by
  have hG : MemLp (fun y => matrixSize (grad w y)) 2 (dx Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr hw
  refine ((matrix_memLp hF).integrable_mul hG).mono' ?_ ?_
  · unfold pair
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    have hd : Measurable (Dx i w) := measurable_fderiv_apply_const ℝ w (axis i)
    exact (hF.eval i).aestronglyMeasurable.inner hd.aestronglyMeasurable
  · exact Eventually.of_forall fun y => pair_le (F y) (grad w y)

private theorem adjoint_test (hw : Finn.Window K T) (hg : LowGradient K T)
    (hp : Helmholtz K P) (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hst : s < t) {g : Field}
    (ht : MemLp g (4/3) (dx (exterior K a))) :
    let w := T.adjoint a unitDrive t s (P a g)
    MemLp w (4/3) (dx (exterior K a)) ∧ tensorNorm (exterior K a) (grad w) 2 < ⊤ := by
  have hq := (Real.HolderConjugate.conjExponent (by norm_num : (1:ℝ) < 4)).symm.lt
  obtain ⟨_, -, hP⟩ := hp _ hq
  rw [dual_four] at hP
  obtain ⟨hp', hs, -⟩ := hP a ha g ht
  have hlag : t-s ∈ Ioc 0 (t-s) := ⟨sub_pos.mpr hst, le_rfl⟩
  constructor
  · obtain ⟨_, -, h⟩ := hw (t-s) hlag.1 _ hq _ le_rfl
    have hb := (h a ha unitDrive unit_speed s t hlag).1
    rw [dual_four] at hb
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4/3 : ℝ≥0∞) ≠ 0)).mpr ?_
    exact (hb _ hp' hs).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp'.eLpNorm_lt_top)
  · obtain ⟨_, -, h⟩ := hg (t-s) hlag.1 _ hq 2 (conj_le_two (by norm_num)) le_rfl
    rw [dual_four, ENNReal.ofReal_ofNat] at h
    exact (h a ha unitDrive unit_speed s t hlag _ hp' hs).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp'.eLpNorm_lt_top)

/-- Duality already forces subtraction in the two propagators. In particular
this does not require linearity of the projection on test functions. -/
theorem subtractive_of_duality (hw : Finn.Window K T) (hg : LowGradient K T)
    (hp : Helmholtz K P) (hd : Duality K T P)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hst : s < t)
    (hz : T.projected a unitDrive t s 0 =ᵐ[dx (exterior K a)] 0) :
    Subtractive (exterior K a) T a t s := by
  have dual := hd a ha unitDrive unit_speed s t hst
  refine ⟨?_, ?_, hz⟩
  · intro u v hu hv hU hV
    have hm {f : Field} := forward_memLp hw ha hst (u := f)
    have hs := solenoidal_sub hu hv hU hV
    refine ae_sub_of_pairing (hm (hu.sub hv) hs) (hm hu hU) (hm hv hV) ?_
    intro g ht
    have h := (dual 4 (by norm_num) 4 le_rfl g (by rwa [dual_four])).1 false
    rw [ENNReal.ofReal_ofNat] at h
    have hf (f : Field) (hf : MemLp f 4 (dx (exterior K a))) (hsf : Solenoidal (exterior K a) f) :
        pairing (exterior K a) (T.forward a unitDrive t s f) g =
          pairing (exterior K a) f (T.adjoint a unitDrive t s (P a g)) := by
      simpa only [flow, Bool.false_eq_true, ↓reduceIte, Bool.not_false, neg_neg] using
        h f ⟨hf, hsf⟩ (integrable_pairing (hm hf hsf) ht)
    rw [hf _ (hu.sub hv) hs, hf u hu hU, hf v hv hV]
    exact pairing_sub hu hv (adjoint_test hw hg hp ha hst ht).1 EventuallyEq.rfl
  · intro F G hF hG
    have hm {H : Force} := divergence_memLp hw ha hst (F := H)
    refine ae_sub_of_pairing (hm (hF.sub hG)) (hm hF) (hm hG) ?_
    intro g ht
    have h := (dual 2 le_rfl 4 (by norm_num) g (by rwa [dual_four])).2
    rw [ENNReal.ofReal_ofNat] at h
    have hgrad := (adjoint_test hw hg hp ha hst ht).2
    rw [h _ (hF.sub hG) (integrable_pairing (hm (hF.sub hG)) ht),
      h _ hF (integrable_pairing (hm hF) ht), h _ hG (integrable_pairing (hm hG) ht)]
    have hsub (A B C : Tensor) : pair (A - B) C = pair A C - pair B C := by
      simp only [pair, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]
    simp only [Pi.sub_apply, hsub]
    rw [integral_sub (integrable_stress_test hF hgrad) (integrable_stress_test hG hgrad)]
    abel

/-- For the usual realization of the projected operator as T(t,s)P, all
operator hypotheses follow from the window bounds and the two dualities. -/
theorem operators_of_duality (hw : Finn.Window K T) (hg : LowGradient K T)
    (hp : Helmholtz K P) (hd : Duality K T P)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hst : s < t)
    (hP : ∀ f, MemLp f 4 (dx (exterior K a)) →
      T.projected a unitDrive t s f =ᵐ[dx (exterior K a)] T.forward a unitDrive t s (P a f)) :
    Operators (exterior K a) T a t s := by
  obtain ⟨_, -, hb⟩ := hp 4 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hb
  have hz : T.projected a unitDrive t s 0 =ᵐ[dx (exterior K a)] 0 := by
    refine (hP 0 MemLp.zero).trans ?_
    obtain ⟨hm, hs, hn⟩ := hb a ha 0 MemLp.zero
    obtain ⟨_, -, h⟩ := hw (t-s) (sub_pos.mpr hst) 4 (by norm_num) 4 (by norm_num)
    have h' := (h a ha unitDrive unit_speed s t ⟨sub_pos.mpr hst, le_rfl⟩).1
    rw [ENNReal.ofReal_ofNat] at h'
    apply (eLpNorm_eq_zero_iff (by norm_num : (4 : ℝ≥0∞) ≠ 0)).mp
    apply nonpos_iff_eq_zero.mp
    exact (h' _ hm hs).1.trans ((mul_le_mul_right hn _).trans (by simp))
  refine ⟨subtractive_of_duality hw hg hp hd ha hst hz, forward_memLp hw ha hst,
    divergence_memLp hw ha hst, ?_⟩
  intro f hf
  obtain ⟨hm, hs, -⟩ := hb a ha f hf
  exact (forward_memLp hw ha hst hm hs).ae_eq (hP f hf).symm

/-- Alternative entry point using the same Helmholtz and adjoint data as
Lemma 2. No separate linearity or spatial integrability assumptions are needed. -/
theorem differenceLaw_of_duality (hE : Lift E) (hw : Finn.Window K T) (hg : LowGradient K T)
    (hp : Helmholtz K P) (hd : Duality K T P)
    (hP : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ s t, s < t → ∀ f, MemLp f 4 (dx (exterior K a)) →
      T.projected a unitDrive t s f =ᵐ[dx (exterior K a)] T.forward a unitDrive t s (P a f)) :
    DifferenceLaw K T E :=
  differenceLaw hE fun a ha s t hst => operators_of_duality hw hg hp hd ha hst (hP a ha s t hst)

end Finn.Difference
