-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TranslateLimitCompact
public import Finn.Translate
public import Finn.WindowVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.TranslateLimit

/-! Passage through the tested mild formula at unit drive. The weak
solution is assumed to have that formula on late intervals. It is not
assumed for a limit. The only singular kernel in the difference of two
formulas is bounded by a constant times (t-r)^(-3/4). -/

variable {K Ω : Set Plane} {T : Evolution} {E φ g j : Field}
  {s t a : ℝ} {v u : Flow} {w : ℕ → Flow} {M : ℝ} {d : ℕ → ℝ}

private theorem tendsto_sub_eNorm {f : ℕ → ℝ} {z : ℝ}
    (h : Tendsto (fun n => ‖f n - z‖ₑ) atTop (𝓝 0)) : Tendsto f atTop (𝓝 z) := by
  have ht : Tendsto (fun n => f n - z) atTop (𝓝 0) :=
    tendsto_zero_iff_eNorm_tendsto_zero.mpr h
  simpa only [sub_add_cancel,zero_add] using ht.add_const z

/-- The dominated differences first give integrability of the limiting
test integrand and only then convergence of its Bochner integrals.
Measurability is recovered from the approximating formulas. -/
private theorem integral_limit {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    (hi : ∀ᶠ n in atTop, Integrable (f n) μ)
    (G : ℝ → ℝ≥0∞) (hG : (∫⁻ r, G r ∂μ) < ⊤)
    (hb : ∀ n, ∀ᵐ r ∂μ, ‖f n r - b r‖ₑ ≤ G r)
    (hl : ∀ᵐ r ∂μ, Tendsto (fun n => ‖f n r - b r‖ₑ) atTop (𝓝 0)) :
    Integrable b μ ∧ Tendsto (fun n => ∫ r, f n r ∂μ) atTop (𝓝 (∫ r, b r ∂μ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hi
  have hm : AEStronglyMeasurable b μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => f (n+N))
      (fun n => (hN _ (Nat.le_add_left _ _)).aestronglyMeasurable) ?_
    filter_upwards [hl] with r hr
    exact (tendsto_sub_eNorm hr).comp (tendsto_add_atTop_nat N)
  have hI : Integrable b μ := by
    have hdiff : Integrable (f N - b) μ :=
      ⟨(hN _ le_rfl).aestronglyMeasurable.sub hm,
        hasFiniteIntegral_iff_eNorm.mpr ((lintegral_mono_ae (hb N)).trans_lt hG)⟩
    simpa only [sub_sub_cancel] using (hN _ le_rfl).sub hdiff
  have ht : Tendsto (fun n => ∫⁻ r, ‖f n r - b r‖ₑ ∂μ) atTop (𝓝 0) := by
    have hz : (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ) = 0 := lintegral_zero
    rw [← hz]
    refine tendsto_lintegral_filter_of_dominated_convergence' G ?_
      (Eventually.of_forall hb) hG.ne hl
    filter_upwards [hi] with n hn
    exact (hn.aestronglyMeasurable.sub hm).eNorm
  refine ⟨hI,tendsto_sub_eNorm (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun _ => zero_le) ?_)⟩
  filter_upwards [hi] with n hn
  rw [← integral_sub hn hI]
  exact eNorm_integral_le_lintegral_eNorm _

private theorem pair_bound (hg : MemLp g 4 (dx Ω)) (hφ : MemLp φ (4/3) (dx Ω)) :
    ‖pairing Ω g φ‖ₑ ≤ eLpNorm g 4 (dx Ω) * eLpNorm φ (4/3) (dx Ω) := by
  have hc : Real.HolderConjugate 4 (4/3) := by constructor <;> norm_num
  have he : ENNReal.ofReal (4/3) = 4/3 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h := Window.pairing_le (Ω := Ω) (f := g) (g := φ) hc
  rw [ENNReal.ofReal_ofNat, he] at h
  exact h hg hφ.eLpNorm_lt_top

/-- L⁴ × L⁴ → L² for the difference of the two signed stresses, with
the Euclidean matrix norm of the window estimate. -/
theorem stress_difference (hg : MemLp g 4 (dx Ω)) (hj : MemLp j 4 (dx Ω)) :
    tensorNorm Ω (-tensor g g - -tensor j j) 2 ≤
      (eLpNorm g 4 (dx Ω) + eLpNorm j 4 (dx Ω)) * eLpNorm (g-j) 4 (dx Ω) := by
  have : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  let S := -tensor g g - -tensor j j
  let A := (fun y => ‖g y‖) + (fun y => ‖j y‖)
  let D := fun y => ‖(g-j) y‖
  have hs : MemLp S 2 (dx Ω) := (Difference.stress_memLp hg).sub (Difference.stress_memLp hj)
  have hm : Continuous matrixSize := by unfold matrixSize; fun_prop
  refine (eLpNorm_mono_ae_real (hm.comp_aestronglyMeasurable hs.aestronglyMeasurable)
    (g := A • D) ?_).trans ((eLpNorm_smul_le_mul_eLpNorm_of_pos
      (p := 4) (q := 4) (by norm_num)).trans ?_)
  · refine ae_of_all _ fun y => ?_
    have he : S y = -(tensor g g y - tensor j j y) := by
      simp only [S,Pi.sub_apply,Pi.neg_apply]
      abel
    have hneg (F : Tensor) : matrixSize (-F) = matrixSize F := by simp [matrixSize]
    change ‖matrixSize (S y)‖ ≤ (‖g y‖ + ‖j y‖) * ‖(g-j) y‖
    rw [Real.norm_of_nonneg (show 0 ≤ matrixSize (S y) from Real.sqrt_nonneg _),he,hneg]
    exact Rigidity.tensor_difference_le g j y
  · unfold A D
    refine mul_le_mul' ((eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans ?_) ?_
    · rw [eLpNorm_norm _ hg.aestronglyMeasurable,eLpNorm_norm _ hj.aestronglyMeasurable]
    · exact (eLpNorm_norm _ (hg.sub hj).aestronglyMeasurable).le

private theorem unit_speed : MeasurableSpeed unitDrive :=
  ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

/-- The time integrand in (9) on a unit-drive interval. -/
def sourceTest (Ω : Set Plane) (T : Evolution) (a t : ℝ) (E φ : Field) (r : ℝ) (g : Field) :=
  pairing Ω (T.divergence a unitDrive t r (-tensor g g) +
    T.projected a unitDrive t r (Dx 0 E - lap E)) φ

private theorem smooth_test_mem (hφ : SmoothTest Ω φ) : MemLp φ (4/3) (dx Ω) :=
  (show MemLp φ (4/3) volume from hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict _

private theorem source_difference (hE : Lift E) (hφ : SmoothTest Ω φ)
    (hop : Difference.Operators Ω T a t s) {C : ℝ≥0∞}
    (hd : ∀ F, MemLp F 2 (dx Ω) →
      eLpNorm (T.divergence a unitDrive t s F) 4 (dx Ω) ≤ C * tensorNorm Ω F 2)
    (hg : MemLp g 4 (dx Ω)) (hj : MemLp j 4 (dx Ω)) :
    ‖sourceTest Ω T a t E φ s g - sourceTest Ω T a t E φ s j‖ₑ ≤
      C * ((eLpNorm g 4 (dx Ω) + eLpNorm j 4 (dx Ω)) * eLpNorm (g-j) 4 (dx Ω)) *
        eLpNorm φ (4/3) (dx Ω) := by
  have hF := Difference.stress_memLp hg
  have hG := Difference.stress_memLp hj
  have hp := hop.pair_source hF hG (Difference.lift_source_memLp hE _) hφ
  have hz := pairing_congr φ
    ((Filter.EventuallyEq.rfl (f := T.divergence a unitDrive t s
      (-tensor g g - -tensor j j))).add hop.projected_zero)
  rw [add_zero] at hz
  unfold sourceTest
  rw [← hp, hz]
  exact (pair_bound (hop.divergence (hF.sub hG)) (smooth_test_mem hφ)).trans
    (mul_le_mul_left ((hd _ (hF.sub hG)).trans (mul_le_mul_right (stress_difference hg hj) _)) _)

/-- The data used by the closedness argument for (9). Everything here
concerns one time slice at a time. There are no joint measurability
requirements on arbitrary extensions of the original weak solution. -/
structure StrongFour (Ω : Set Plane) (E : Field) (w : ℕ → Flow) (u : Flow)
    (L : ℝ≥0∞) : Prop where
  finite : L < ⊤
  norm : ∀ n s, eLpNorm (w n s) 4 (dx Ω) ≤ L
  limitNorm : ∀ s, eLpNorm (u s) 4 (dx Ω) ≤ L
  sol : ∀ n s, Solenoidal Ω (w n s + E)
  limitSol : ∀ s, Solenoidal Ω (u s + E)
  strong : ∀ s, Tendsto (fun n => eLpNorm (w n s - u s) 4 (dx Ω)) atTop (𝓝 0)

variable {L : ℝ≥0∞}

theorem StrongFour.mem (p : StrongFour Ω E w u L) (n : ℕ) (s : ℝ) :
    MemLp (w n s) 4 (dx Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((p.norm n s).trans_lt p.finite)

theorem StrongFour.limitMem (p : StrongFour Ω E w u L) (s : ℝ) :
    MemLp (u s) 4 (dx Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((p.limitNorm s).trans_lt p.finite)

/-- Continue the velocity constantly to the left before translating. -/
def clamped (v : Flow) (d : ℕ → ℝ) (n : ℕ) (s : ℝ) : Field := v (max (s + d n) 3)

/-- A mild representative may differ from both the given weak solution
and its continuous version on a separate spatial null set at each time. -/
theorem Profiles.strongFour {h : Speed} {z : Flow} (p : Profiles Ω v M d w u) (hM : 0 ≤ M)
    (hE : Lift E) (hh : Start h) (hv : WeakSolution Ω E h 0 v)
    (hz : ∀ s ≥ (3:ℝ), v s =ᵐ[dx Ω] z s) :
    StrongFour Ω E (clamped z d) u (4 * ENNReal.ofReal M) := by
  have he (n : ℕ) (s : ℝ) : w n s =ᵐ[dx Ω] clamped z d n s :=
    (p.rep n s).symm.trans (hz _ (le_max_right _ _))
  refine ⟨by finiteness,?_,fun s => four_of_size (p.meas_limit_slice s) (size_at p.sizeLimit s),
    ?_,p.solenoidal_limit hE hh hv,?_⟩
  · intro n s
    exact (eLpNorm_congr_ae (he n s).symm).le.trans
      (four_of_size (p.meas_slice n s) (size_at (p.size n) s))
  · intro n s φ hφ
    rw [← p.solenoidal hh hv n s φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [he n s] with y hy
    simp only [Pi.add_apply,hy]
  · intro s
    have hl := p.strong hM s (q := 4) le_rfl
    norm_num only [Nat.cast_ofNat] at hl
    exact hl.congr fun n => eLpNorm_congr_ae ((he n s).sub EventuallyEq.rfl)

private theorem kernel_finite (hst : s < t) (C : ℝ) :
    (∫⁻ r in Ioo s t, ENNReal.ofReal (C * decay (t-r) 2 4 (1/2))) < ⊤ := by
  have he : (-(1/2 + 1/2 - ((4:ℝ≥0∞)⁻¹).toReal) : ℝ) = -3/4 := by norm_num
  have h := (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage
    (measurableSet_Ioo (a := 0) (b := t-s)) (f := fun r => ENNReal.ofReal (r ^ (-3/4 : ℝ)))
    (by fun_prop)
  have hs : (fun r => t-r) ⁻¹' Ioo 0 (t-s) = Ioo s t := by
    ext r
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hs, Window.lintegral_power (sub_pos.mpr hst) (by norm_num)] at h
  refine (lintegral_mono_ae (g := fun r => ENNReal.ofReal C *
    ENNReal.ofReal ((t-r)^(-3/4 : ℝ))) ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [decay,he,ENNReal.ofReal_mul' (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h]
    finiteness

private theorem small_error {e : ℕ → ℝ≥0∞} {A B : ℝ≥0∞}
    (hA : A < ⊤) (hB : B < ⊤) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => A * e n * B) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul he (Or.inr hA.ne)
  simpa only [mul_zero,zero_mul] using ENNReal.Tendsto.mul_const ht (Or.inr hB.ne)

/-- Convergence of the inhomogeneous terms in the tested formula. The
lift contributions cancel before applying the divergence estimate. -/
theorem source_limit (hw : Window K T) (hE : Lift E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hop : ∀ r < t, Difference.Operators (exterior K a) T a t r)
    (hst : s < t) (hφ : SmoothTest (exterior K a) φ) (p : StrongFour (exterior K a) E w u L)
    (hi : ∀ᶠ n in atTop, IntegrableOn
      (fun r => sourceTest (exterior K a) T a t E φ r (w n r)) (Ioo s t)) :
    IntegrableOn (fun r => sourceTest (exterior K a) T a t E φ r (u r)) (Ioo s t) ∧
    Tendsto (fun n => ∫ r in Ioo s t, sourceTest (exterior K a) T a t E φ r (w n r)) atTop
      (𝓝 (∫ r in Ioo s t, sourceTest (exterior K a) T a t E φ r (u r))) := by
  obtain ⟨C,_,hc⟩ := hw (t-s) (sub_pos.mpr hst) 2 (by norm_num) 4 (by norm_num)
  let A := fun r => ENNReal.ofReal (C * decay (t-r) 2 4 (1/2))
  let B := eLpNorm φ (4/3) (dx (exterior K a))
  have hB : B < ⊤ := (smooth_test_mem hφ).eLpNorm_lt_top
  have hL : L + L < ⊤ := ENNReal.add_lt_top.mpr ⟨p.finite,p.finite⟩
  have he (r : ℝ) (hr : r ∈ Ioo s t) (n : ℕ) :
      ‖sourceTest (exterior K a) T a t E φ r (w n r) -
        sourceTest (exterior K a) T a t E φ r (u r)‖ₑ ≤
      A r * (L + L) * eLpNorm (w n r - u r) 4 (dx (exterior K a)) * B := by
    have hd := (hc a ha unitDrive unit_speed r t
      ⟨sub_pos.mpr hr.2,sub_le_sub_left hr.1.le _⟩).2 le_rfl
    rw [ENNReal.ofReal_ofNat] at hd
    rw [mul_assoc (A r)]
    exact (source_difference hE hφ (hop r hr.2) hd (p.mem n r) (p.limitMem r)).trans
      (mul_le_mul_left (mul_le_mul_right (mul_le_mul_left (add_le_add
        (p.norm n r) (p.limitNorm r)) _) _) _)
  refine integral_limit hi (fun r => A r * (L+L) * (L+L) * B) ?_ ?_ ?_
  · rw [lintegral_mul_const' _ _ hB.ne, lintegral_mul_const' _ _ hL.ne,
      lintegral_mul_const' _ _ hL.ne]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (kernel_finite hst C) hL) hL) hB
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (he r hr n).trans (mul_le_mul_left (mul_le_mul_right
      ((eLpNorm_sub_le (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
        (add_le_add (p.norm n r) (p.limitNorm r))) _) _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (small_error (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL) hB (p.strong r))
      (fun _ => zero_le) (he r hr)

private theorem lift_four (Ω : Set Plane) (hE : Lift E) : MemLp E 4 (dx Ω) :=
  (show MemLp E 4 volume from hE.1.continuous.memLp_of_hasCompactSupport hE.2.1).restrict _

private theorem terminal_limit (p : StrongFour Ω E w u L) (hE : Lift E)
    (hφ : SmoothTest Ω φ) (t : ℝ) :
    Tendsto (fun n => pairing Ω (w n t + E) φ) atTop (𝓝 (pairing Ω (u t + E) φ)) := by
  have he := ENNReal.Tendsto.mul_const (p.strong t)
    (Or.inr (smooth_test_mem hφ).eLpNorm_lt_top.ne)
  rw [zero_mul] at he
  refine tendsto_sub_eNorm (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds he (fun _ => zero_le) fun n => ?_)
  have hw := (p.mem n t).add (lift_four Ω hE)
  have hu := (p.limitMem t).add (lift_four Ω hE)
  rw [← Difference.pairing_sub hw hu (smooth_test_mem hφ) EventuallyEq.rfl,
    add_sub_add_right_eq_sub]
  exact pair_bound ((p.mem n t).sub (p.limitMem t)) (smooth_test_mem hφ)

private theorem forward_limit (hw : Window K T) (hE : Lift E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hop : Difference.Operators (exterior K a) T a t s) (hst : s < t)
    (hφ : SmoothTest (exterior K a) φ) (p : StrongFour (exterior K a) E w u L) :
    Tendsto (fun n => pairing (exterior K a) (T.forward a unitDrive t s (w n s + E)) φ)
      atTop (𝓝 (pairing (exterior K a) (T.forward a unitDrive t s (u s + E)) φ)) := by
  obtain ⟨C,_,hC⟩ := hw (t-s) (sub_pos.mpr hst) 4 (by norm_num) 4 (by norm_num)
  have hb := (hC a ha unitDrive unit_speed s t ⟨sub_pos.mpr hst,le_rfl⟩).1
  rw [ENNReal.ofReal_ofNat] at hb
  have he := small_error (ENNReal.ofReal_lt_top (r := C * decay (t-s) 4 4 0))
    (smooth_test_mem hφ).eLpNorm_lt_top (p.strong s)
  refine tendsto_sub_eNorm (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds he (fun _ => zero_le) fun n => ?_)
  have h₁ := (p.mem n s).add (lift_four _ hE)
  have h₂ := (p.limitMem s).add (lift_four _ hE)
  have hd := Difference.solenoidal_sub h₁ h₂ (p.sol n s) (p.limitSol s)
  rw [← hop.pair_forward h₁ h₂ (p.sol n s) (p.limitSol s) hφ,add_sub_add_right_eq_sub]
  rw [add_sub_add_right_eq_sub] at hd
  have hm := (p.mem n s).sub (p.limitMem s)
  exact (pair_bound (hop.forward hm hd) (smooth_test_mem hφ)).trans
    (mul_le_mul_left (hb _ hm hd).1 _)

/-- Equation (9) for one interval and one test. At unit drive the
Stieltjes measure is zero. -/
def Formula (Ω : Set Plane) (T : Evolution) (a : ℝ) (E : Field) (v : Flow)
    (s t : ℝ) (φ : Field) : Prop :=
  IntegrableOn (fun r => sourceTest Ω T a t E φ r (v r)) (Ioo s t) ∧
  pairing Ω (v t + E) φ = pairing Ω (T.forward a unitDrive t s (v s + E)) φ +
    ∫ r in Ioo s t, sourceTest Ω T a t E φ r (v r)

theorem duhamel_iff (I : Set ℝ) :
    (Trajectory.mk a unitDrive I v (negativeProduct v v) 1).Duhamel K T E ↔
    ∀ s ∈ I, ∀ t ∈ I, s < t → ∀ φ : Field, SmoothTest (exterior K a) φ →
      Formula (exterior K a) T a E v s t φ := by
  simp only [Trajectory.Duhamel,Trajectory.z,negativeProduct,Translate.unitDrive_measure,
    Translate.unitDrive_apply,one_pow,one_mul,one_smul,Measure.restrict_zero,
    integral_zero_measure,add_zero,Formula,sourceTest,IntegrableOn,integrable_zero_measure,
    true_and]

/-- Closedness on one fixed time window. The eventual mild identities
give the temporal measurability needed in the limit. -/
theorem formula_limit (hw : Window K T) (hE : Lift E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hop : ∀ r < t, Difference.Operators (exterior K a) T a t r) (hst : s < t)
    (hφ : SmoothTest (exterior K a) φ) (p : StrongFour (exterior K a) E w u L)
    (hf : ∀ᶠ n in atTop, Formula (exterior K a) T a E (w n) s t φ) :
    Formula (exterior K a) T a E u s t φ := by
  obtain ⟨hi,ht⟩ := source_limit hw hE ha hop hst hφ p (hf.mono fun _ h => h.1)
  exact ⟨hi,tendsto_nhds_unique (terminal_limit p hE hφ t)
    (((forward_limit hw hE ha (hop s hst) hst hφ p).add ht).congr'
      (hf.mono fun _ h => h.2.symm))⟩

/-- The remaining weak-to-mild input concerns only the given solution
at actual late times. One mild representative suffices on this interval
of constant speed, independently of the choice made for regularity. -/
def LateMild (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Start h → ∀ v, WeakSolution (exterior K a) E h 0 v →
    flowSize (exterior K a) v < ⊤ →
    ∃ z : Flow, (∀ s ≥ (3:ℝ), v s =ᵐ[dx (exterior K a)] z s) ∧
      (Trajectory.mk a unitDrive (Ici 3) z (negativeProduct z z) 1).Duhamel K T E

/-- Transfer a single tested identity by an autonomous time translation.
The values of the translated velocity before the lower endpoint are free. -/
theorem Formula.translate {b : ℝ} (hT : Translate.Autonomous K T a)
    (hE : Lift E) (hst : s < t)
    (hm : ∀ r, MemLp (u r) 4 (dx (exterior K a)))
    (hs : Solenoidal (exterior K a) (u s + E))
    (he : ∀ r ≥ s, u r = v (r+b))
    (hf : Formula (exterior K a) T a E v (s+b) (t+b) φ) :
    Formula (exterior K a) T a E u s t φ := by
  let f := fun r => sourceTest (exterior K a) T a (t+b) E φ r (v r)
  let g := fun r => sourceTest (exterior K a) T a t E φ r (u r)
  have hfg : EqOn g (fun r => f (r+b)) (Ioo s t) := by
    intro r hr
    have hd := hT.divergence t r b hr.2 _ (Difference.stress_memLp (hm r))
    have hp := hT.projected t r b hr.2 _ (Difference.lift_source_memLp hE 2)
    dsimp only [f,g,sourceTest]
    rw [← he r hr.1.le]
    exact (pairing_congr φ (hd.add hp)).symm
  have hp := measurePreserving_add_right volume b
  have hb := measurableEmbedding_addRight b
  have hi : IntegrableOn f (Ioo (s+b) (t+b)) := hf.1
  rw [← image_add_const_Ioo, hp.integrableOn_image hb] at hi
  have hint : (∫ r in Ioo s t, g r) = ∫ r in Ioo (s+b) (t+b), f r := by
    rw [setIntegral_congr_fun measurableSet_Ioo hfg, ← image_add_const_Ioo,
      hp.setIntegral_image_emb hb]
  have hfw := pairing_congr φ (hT.forward t s b hst _ ((hm s).add (lift_four _ hE)) hs)
  have heq := hf.2
  rw [← he s le_rfl,← he t hst.le,hfw] at heq
  refine ⟨hi.congr_fun hfg.symm measurableSet_Ioo,?_⟩
  exact heq.trans (congrArg (_ + ·) hint.symm)

/-- The mild formula passes to the limit with the standard positive-lag
operator laws and Lemma 2. No closedness principle is used here. -/
theorem mildClosure (hE : Lift E) (hw : Window K T)
    (hop : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ s t, s < t → Difference.Operators (exterior K a) T a t s)
    (hT : ∀ a ∈ Ioc (0:ℝ) (1/4), Translate.Autonomous K T a)
    (hm : LateMild K T E) : MildClosure K T E := by
  intro a ha h hh v hv M hM hX d w u p
  obtain ⟨z,hz,hD⟩ := hm a ha h hh v hv (hX.trans_lt ENNReal.ofReal_lt_top)
  have hF := (duhamel_iff _).mp hD
  have h₄ := p.strongFour hM hE hh hv hz
  refine (duhamel_iff _).mpr ?_
  intro s _ t _ hst φ hφ
  apply formula_limit hw hE ha (fun r hr => hop a ha r t hr) hst hφ h₄
  filter_upwards [p.times.eventually (eventually_ge_atTop (3-s))] with n hn
  have he (r : ℝ) (hr : s ≤ r) : clamped z d n r = z (r+d n) := by
    rw [clamped,max_eq_left (show 3 ≤ r + d n by linarith)]
  exact Formula.translate (hT a ha) hE hst (h₄.mem n) (h₄.sol n s) he
    (hF _ (mem_Ici.mpr (by linarith)) _ (mem_Ici.mpr (by linarith))
      (add_lt_add_left hst _) φ hφ)

/-- Section 5, including passage through (9). The PDE inputs on the
original weak solution are late Hölder regularity and its late mild
representation. The operator inputs are shared with the window,
difference and translation arguments. -/
theorem translateCompactness_of_window (hK : Body K) (hE : Lift E)
    (hreg : LateHolder K E) (hm : LateMild K T E) (hw : Window K T)
    (hop : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ s t, s < t → Difference.Operators (exterior K a) T a t s)
    (hT : ∀ a ∈ Ioc (0:ℝ) (1/4), Translate.Autonomous K T a) :
    TranslateCompactness K T E :=
  translateCompactness hK hE hreg (mildClosure hE hw hop hT hm)

/-- The two adjoint identities and the Helmholtz realization used by the
difference argument already provide all the positive-lag operator laws
needed here, apart from time-translation invariance. -/
theorem translateCompactness_of_duality {P : Window.Projection}
    (hK : Body K) (hE : Lift E) (hreg : LateHolder K E) (hm : LateMild K T E)
    (hw : Window K T) (hg : Window.LowGradient K T) (hp : Window.Helmholtz K P)
    (hd : Window.Duality K T P)
    (hP : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ s t, s < t → ∀ f, MemLp f 4 (dx (exterior K a)) →
      T.projected a unitDrive t s f =ᵐ[dx (exterior K a)] T.forward a unitDrive t s (P a f))
    (hT : ∀ a ∈ Ioc (0:ℝ) (1/4), Translate.Autonomous K T a) :
    TranslateCompactness K T E :=
  translateCompactness_of_window hK hE hreg hm hw (fun a ha s t hst =>
    Difference.operators_of_duality hw hg hp hd ha hst (hP a ha s t hst)) hT

end Finn.TranslateLimit
