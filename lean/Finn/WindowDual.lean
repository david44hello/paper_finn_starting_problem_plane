-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Window

/-! Duality for finite real exponents. The norm recovery argument only tests
against functions whose pairing is integrable, even before proving the bound.
The measure need not be finite. -/

variable {r p : ℝ} {μ : Measure Plane}

theorem norm_formula {E : Type} [NormedAddCommGroup E] {u : Plane → E}
    (hr : 0 < r) (hu : AEStronglyMeasurable u μ) :
    eLpNorm u (ENNReal.ofReal r) μ = (∫⁻ y, ‖u y‖ₑ ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hu, ENNReal.toReal_ofReal hr.le]

private theorem cancel_power (hrp : r.HolderConjugate p) {I C : ℝ≥0∞}
    (hi : I < ⊤) (h : I ≤ C * I ^ (1 / p)) : I ^ (1 / r) ≤ C := by
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hrp.pos)]
    exact zero_le
  have hp := (one_div_pos.mpr hrp.symm.pos).le
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr h0) hp).ne'
    (ENNReal.rpow_lt_top_of_nonneg hp hi.ne).ne).mp
  rw [← ENNReal.rpow_add _ _ h0 hi.ne, one_div, one_div, hrp.inv_add_inv_eq_one, ENNReal.rpow_one]
  simpa only [one_div] using h

private def probe (r : ℝ) (x : Vec) := ‖x‖ ^ (r-2) • x

private theorem probe_norm (hrp : r.HolderConjugate p) (x : Vec) :
    ‖probe r x‖ₑ ^ p = ‖x‖ₑ ^ r := by
  have heq : ‖probe r x‖ = ‖x‖ ^ (r-1) := by
    rcases eq_or_ne x 0 with h | h
    · simp [h, probe, Real.zero_rpow hrp.sub_one_ne_zero]
    rw [probe, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_add_one (norm_ne_zero_iff.mpr h), show r-2+1 = r-1 by ring]
  rw [← ofReal_norm, heq, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hrp.sub_one_pos.le,
    ofReal_norm, ← ENNReal.rpow_mul, hrp.sub_one_mul_conj]

private theorem probe_inner (hr : 0 < r) {x y : Vec} (h : y = x ∨ y = 0) :
    inner ℝ x (probe r y) = ‖y‖ ^ r := by
  rcases h with rfl | rfl
  · rw [probe, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← Real.rpow_two, ← Real.rpow_add' (norm_nonneg _) (by linarith : r-2+2 ≠ 0),
      sub_add_cancel]
  · simp [probe, Real.zero_rpow hr.ne']

/-- Recover the norm of each finite truncation by testing the original field. -/
private theorem truncation_le (hrp : r.HolderConjugate p) {u v : Field} {C : ℝ≥0∞}
    (hv : MemLp v (ENNReal.ofReal r) μ) (htr : ∀ y, v y = u y ∨ v y = 0)
    (htest : ∀ g : Field, MemLp g (ENNReal.ofReal p) μ →
      Integrable (fun y => inner ℝ (u y) (g y)) μ →
      ‖∫ y, inner ℝ (u y) (g y) ∂μ‖ₑ ≤ C * eLpNorm g (ENNReal.ofReal p) μ) :
    eLpNorm v (ENNReal.ofReal r) μ ≤ C := by
  let g : Field := fun y => probe r (v y)
  have hm : AEStronglyMeasurable g μ := by
    have h : Measurable (probe r) := by unfold probe; fun_prop
    exact (h.comp_aemeasurable hv.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hn : ∀ y, ‖g y‖ₑ ^ p = ‖v y‖ₑ ^ r := fun y => probe_norm hrp _
  have hr0 := (ENNReal.ofReal_pos.mpr hrp.pos).ne'
  have hi := (memLp_iff_lintegral_rpow_eNorm_lt_top hr0 ENNReal.ofReal_ne_top
    hv.aestronglyMeasurable).mp hv
  rw [ENNReal.toReal_ofReal hrp.nonneg] at hi
  have hg : MemLp g (ENNReal.ofReal p) μ := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hrp.symm.pos).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hrp.symm.nonneg]
    simp_rw [hn]
    exact hi
  have he : (fun y => inner ℝ (u y) (g y)) = fun y => ‖v y‖ ^ r :=
    funext fun y => probe_inner hrp.pos (htr y)
  have hvint := hv.integrable_norm_rpow hr0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hrp.nonneg] at hvint
  have heint : Integrable (fun y => inner ℝ (u y) (g y)) μ := he.symm ▸ hvint
  have hb := htest g hg heint
  rw [he, Real.eNorm_eq_ofReal (integral_nonneg (fun _ => by positivity)),
    ofReal_integral_eq_lintegral_ofReal hvint (ae_of_all _ (fun _ => by positivity)),
    norm_formula hrp.symm.pos hm] at hb
  simp_rw [hn, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hrp.nonneg,
    ofReal_norm] at hb
  rw [norm_formula hrp.pos hv.aestronglyMeasurable]
  exact cancel_power hrp hi hb

theorem norm_le_of_test [SigmaFinite μ] (hrp : r.HolderConjugate p) {u : Field} {C : ℝ≥0∞}
    (hu : AEStronglyMeasurable u μ)
    (htest : ∀ g : Field, MemLp g (ENNReal.ofReal p) μ →
      Integrable (fun y => inner ℝ (u y) (g y)) μ →
      ‖∫ y, inner ℝ (u y) (g y) ∂μ‖ₑ ≤ C * eLpNorm g (ENNReal.ofReal p) μ) :
    eLpNorm u (ENNReal.ofReal r) μ ≤ C := by
  let S (n : ℕ) := spanningSets μ n ∩ {y | ‖hu.mk u y‖ ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (S n) := (measurableSet_spanningSets μ n).inter
    (measurableSet_le (hu.stronglyMeasurable_mk.measurable.norm) measurable_const)
  let v (n : ℕ) := (S n).indicator u
  have hv (n : ℕ) : MemLp (v n) (ENNReal.ofReal r) μ := by
    rw [show v n = (S n).indicator u from rfl, memLp_indicator_iff_restrict (hs n).nullMeasurableSet]
    have : IsFiniteMeasure (μ.restrict (S n)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)⟩
    apply MemLp.of_bound hu.restrict (n : ℝ)
    filter_upwards [ae_restrict_mem (hs n), ae_restrict_of_ae hu.ae_eq_mk] with y hy hy'
    rw [hy']
    exact hy.2
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := v)
    (Eventually.of_forall fun n => truncation_le hrp (hv n) ?_ htest)
    (fun n => (hv n).aestronglyMeasurable) hu ?_
  · intro y
    by_cases h : y ∈ S n <;> simp [v, h]
  · apply ae_of_all
    intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_spanningSets μ y,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖hu.mk u y‖)] with n hn hn'
    exact (indicator_of_mem (show y ∈ S n from ⟨hn, hn'⟩) u).symm


theorem matrix_memLp {F : Force} {q : ℝ≥0∞} (hf : MemLp F q μ) :
    MemLp (fun y => matrixSize (F y)) q μ := by
  have hm : Continuous matrixSize := by unfold matrixSize; fun_prop
  apply hf.of_le_mul (c := 2) (hm.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  apply ae_of_all
  intro y
  rw [matrixSize, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 2, ‖F y‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) _
    _ ≤ _ := by simp; nlinarith [sq_nonneg ‖F y‖]

theorem pair_le (A B : Tensor) : ‖pair A B‖ ≤ matrixSize A * matrixSize B :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_inner_le_norm (A i) (B i)).trans
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _))

private theorem integral_holder {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    (hrp : r.HolderConjugate p) {f : Plane → E} {g : Plane → G}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (v : Plane → ℝ) (hv : ∀ y, ‖v y‖ ≤ ‖f y‖ * ‖g y‖) :
    ‖∫ y, v y ∂μ‖ₑ ≤ eLpNorm f (ENNReal.ofReal r) μ * eLpNorm g (ENNReal.ofReal p) μ := by
  rw [norm_formula hrp.pos hf, norm_formula hrp.symm.pos hg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (le_trans (lintegral_mono ?_) (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrp hf.eNorm hg.eNorm))
  intro y
  simp only [Pi.mul_apply, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hv y)

theorem pairing_le {Ω : Set Plane} (hrp : r.HolderConjugate p) {f g : Field}
    (hf : MemLp f (ENNReal.ofReal r) (dx Ω))
    (hg : eLpNorm g (ENNReal.ofReal p) (dx Ω) < ⊤) :
    ‖pairing Ω f g‖ₑ ≤
      eLpNorm f (ENNReal.ofReal r) (dx Ω) * eLpNorm g (ENNReal.ofReal p) (dx Ω) :=
  integral_holder hrp hf.aestronglyMeasurable (aestronglyMeasurable_of_eLpNorm_lt_top hg)
    _ fun _ => norm_inner_le_norm _ _

theorem tensor_pairing_le {Ω : Set Plane} (hrp : r.HolderConjugate p) {F G : Force}
    (hf : MemLp F (ENNReal.ofReal r) (dx Ω))
    (hg : tensorNorm Ω G (ENNReal.ofReal p) < ⊤) :
    ‖∫ y, pair (F y) (G y) ∂dx Ω‖ₑ ≤
      tensorNorm Ω F (ENNReal.ofReal r) * tensorNorm Ω G (ENNReal.ofReal p) := by
  apply integral_holder hrp (matrix_memLp hf).aestronglyMeasurable
    (aestronglyMeasurable_of_eLpNorm_lt_top hg)
  intro y
  have hs (A : Tensor) : ‖matrixSize A‖ = matrixSize A :=
    Real.norm_of_nonneg (Real.sqrt_nonneg _)
  simpa only [hs] using pair_le (F y) (G y)


/-! The endpoint uses L¹ tests. The attenuated test below keeps both the
test and its pairing bounded on sets of finite measure. -/

private def attenuate (x : Vec) : Vec := (1 + ‖x‖ ^ 2)⁻¹ • x

private theorem attenuate_norm (x : Vec) : ‖attenuate x‖ = ‖x‖ / (1 + ‖x‖ ^ 2) := by
  rw [attenuate, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]

private theorem attenuate_inner (x : Vec) :
    inner ℝ x (attenuate x) = ‖x‖ * ‖attenuate x‖ := by
  rw [attenuate_norm, attenuate, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem norm_top_le_of_test [SigmaFinite μ] {u : Field} {C : ℝ≥0∞}
    (hu : AEStronglyMeasurable u μ)
    (htest : ∀ g : Field, MemLp g 1 μ → Integrable (fun y => inner ℝ (u y) (g y)) μ →
      ‖∫ y, inner ℝ (u y) (g y) ∂μ‖ₑ ≤ C * eLpNorm g 1 μ) :
    eLpNorm u ⊤ μ ≤ C := by
  let v : Field := fun x => attenuate (u x)
  have hv : AEStronglyMeasurable v μ := by
    have hm : Measurable attenuate := by unfold attenuate; fun_prop
    exact (hm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  suffices (fun x => ‖u x‖ₑ * ‖v x‖ₑ) ≤ᵐ[μ] fun x => C * ‖v x‖ₑ by
    rw [eLpNorm_exponent_top hu]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [this] with x hx
    by_cases hz : u x = 0
    · simp [hz]
    have hn : v x ≠ 0 := smul_ne_zero (by positivity : (1 + ‖u x‖ ^ 2)⁻¹ ≠ 0) hz
    exact (ENNReal.mul_le_mul_iff_left (eNorm_ne_zero.mpr hn) (by finiteness)).mp hx
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (hu.eNorm.mul hv.eNorm)
  intro s hs hμ
  have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hvs : MemLp (s.indicator v) 1 μ := by
    rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
    apply MemLp.of_bound hv.restrict 1
    apply ae_of_all
    intro x
    rw [show v x = attenuate (u x) from rfl, attenuate_norm, div_le_one (by positivity)]
    nlinarith [sq_nonneg (‖u x‖ - 1)]
  let W := fun x => ‖u x‖ * ‖v x‖
  have hW : Integrable W (μ.restrict s) := by
    apply memLp_one_iff_integrable.mp
    refine MemLp.of_bound (hu.norm.mul hv.norm).restrict 1 (ae_of_all _ ?_)
    intro x
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖u x‖ * ‖v x‖),
      show v x = attenuate (u x) from rfl, attenuate_norm, ← mul_div_assoc,
      div_le_one (by positivity)]
    nlinarith
  have he : (fun x => inner ℝ (u x) (s.indicator v x)) = s.indicator W := by
    ext x
    by_cases h : x ∈ s
    · simpa only [indicator_of_mem h, W, v] using attenuate_inner (u x)
    · simp [h]
  have hpair := htest (s.indicator v) hvs (by
    rw [he, integrable_indicator_iff hs]
    exact hW)
  rw [he, integral_indicator hs, Real.eNorm_eq_ofReal (integral_nonneg (fun x =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))), ofReal_integral_eq_lintegral_ofReal hW
      (ae_of_all _ (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))),
    eLpNorm_one_eq_lintegral_eNorm hvs.aestronglyMeasurable] at hpair
  simp_rw [W, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
    eNorm_indicator_eq_indicator_eNorm] at hpair
  rw [lintegral_indicator hs] at hpair
  exact hpair.trans (lintegral_const_mul_le _ _)

theorem pairing_top_le {Ω : Set Plane} {f g : Field} (hg : MemLp g 1 (dx Ω)) :
    ‖pairing Ω f g‖ₑ ≤ eLpNorm f ⊤ (dx Ω) * eLpNorm g 1 (dx Ω) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ← lintegral_const_mul'' _ hg.aestronglyMeasurable.eNorm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_le_eLpNormEssSup (μ := dx Ω) (f := f)] with x hx
  refine (eNorm_inner_le_eNorm (f x) (g x)).trans (mul_le_mul_left ?_ _)
  by_cases hm : AEStronglyMeasurable f (dx Ω)
  · rwa [eLpNorm_exponent_top hm]
  · simp [eLpNorm_of_not_aestronglyMeasurable hm]

end Finn.Window
