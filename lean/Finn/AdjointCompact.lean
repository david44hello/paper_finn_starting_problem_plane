-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AdjointFree
public import Finn.Vanish

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Finn.Adjoint

/-! Compactness of the free samples in Lemma 3. The two parameters are the
elapsed time and accumulated drift. Rescaling to a fixed probability measure
also treats sequences whose elapsed times tend to zero. -/

variable {g : Field} {τ : ℝ}

private theorem heatDensity_scale (hτ : 0 < τ) (z : Plane) :
    τ * heatDensity τ (Real.sqrt τ • z) = heatDensity 1 z := by
  have hsq : radius (Real.sqrt τ • z) ^ 2 = τ * radius z ^ 2 := by
    simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Real.sq_sqrt (by positivity : 0 ≤ z.1 ^ 2 + z.2 ^ 2)]
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hτ.le, mul_add]
  unfold heatDensity
  rw [hsq, show -(τ * radius z ^ 2) / (4 * τ) = -(radius z ^ 2) / (4 * 1) by
    field_simp]
  field_simp

private theorem integral_heatMeasure_scale (hτ : 0 < τ) (f : Field) :
    (∫ z, f z ∂heatMeasure τ) = ∫ z, f (Real.sqrt τ • z) ∂heatMeasure 1 := by
  rw [integral_heatMeasure hτ, integral_heatMeasure one_pos]
  have hscale := Measure.integral_comp_smul_of_nonneg volume
    (fun z => heatDensity τ z • f z) (Real.sqrt τ) (hR := Real.sqrt_nonneg τ)
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane, Module.finrank_prod]
  rw [hdim, Real.sq_sqrt hτ.le] at hscale
  rw [← smul_inv_smul₀ hτ.ne' (∫ z, heatDensity τ z • f z), ← hscale, ← integral_smul]
  simp_rw [smul_smul, heatDensity_scale hτ]

private def shift (b : ℝ × ℝ) (z : Plane) : Plane :=
  (b.2, 0) - Real.sqrt b.1 • z

private def average (g : Field) (b : ℝ × ℝ) : Field :=
  fun y => ∫ z, g (shift b z + y) ∂heatMeasure 1

private theorem continuous_shift (b : ℝ × ℝ) : Continuous (shift b) := by
  unfold shift
  fun_prop

private theorem continuous_translate (hg : Continuous g) (b : ℝ × ℝ) :
    Continuous (fun p : Plane × Plane => g (shift b p.2 + p.1)) :=
  hg.comp (((continuous_shift b).comp continuous_snd).add continuous_fst)

private theorem free_eq_average (g : Field) (h : Speed) (t : ℝ) (hτ : 0 ≤ τ) :
    freeAdjoint h t τ g = average g (τ, ∫ s in t-τ..t, h s) := by
  funext y
  rcases hτ.eq_or_lt with he | hpos
  · subst τ
    let _ := probability_heatMeasure (τ := 1) one_pos
    simp [freeAdjoint, average, shift, show ((0, 0) : Plane) = 0 from rfl]
  · rw [freeAdjoint_eq_average hpos, integral_heatMeasure_scale hpos]
    rfl

private theorem translation_continuous (hg : MemLp g 2 volume) :
    Continuous (fun d : Plane => DomAddAct.mk d +ᵥ hg.toLp g) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  exact DomAddAct.continuous_mk.vadd continuous_const

private theorem translation_edist (hg : MemLp g 2 volume) (a b : Plane) :
    edist (DomAddAct.mk a +ᵥ hg.toLp g) (DomAddAct.mk b +ᵥ hg.toLp g) =
      eLpNorm (fun y => g (a + y) - g (b + y)) 2 volume := by
  rw [DomAddAct.mk_vadd_toLp, DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
  rfl

private theorem average_memLp (hg : Continuous g) (hs : HasCompactSupport g) (b : ℝ × ℝ) :
    MemLp (average g b) 2 volume := by
  let _ := probability_heatMeasure (τ := 1) one_pos
  have hm : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hs
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  exact (average_shift_le (heatMeasure 1) (continuous_shift b) hg
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by finiteness)).trans_lt hm.eLpNorm_lt_top

private theorem average_difference_le (hg : Continuous g) (hs : HasCompactSupport g)
    (hm : MemLp g 2 volume) (a b : ℝ × ℝ) :
    eLpNorm (average g a - average g b) 2 volume ≤
      (∫⁻ z, edist (DomAddAct.mk (shift a z) +ᵥ hm.toLp g)
        (DomAddAct.mk (shift b z) +ᵥ hm.toLp g) ^ (2 : ℝ) ∂heatMeasure 1) ^ (1/2 : ℝ) := by
  let _ := probability_heatMeasure (τ := 1) one_pos
  have hi (d : ℝ × ℝ) (y : Plane) :
      Integrable (fun z => g (shift d z + y)) (heatMeasure 1) := by
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hg
    have hc : Continuous (fun z => g (shift d z + y)) :=
      hg.comp ((continuous_shift d).add continuous_const)
    exact Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  let F := fun y z => g (shift a z + y) - g (shift b z + y)
  have hsub : average g a - average g b = fun y => ∫ z, F y z ∂heatMeasure 1 := by
    funext y
    exact (integral_sub (hi a y) (hi b y)).symm
  have hc : Continuous (Function.uncurry F) :=
    (continuous_translate hg a).sub (continuous_translate hg b)
  rw [hsub]
  simp_rw [translation_edist]
  simpa only [ENNReal.toReal_ofNat] using
    eLpNorm_average_le (heatMeasure 1) hc (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by finiteness)

private theorem average_tendsto (hg : Continuous g) (hs : HasCompactSupport g)
    {b : ℕ → ℝ × ℝ} {b₀ : ℝ × ℝ} (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun n => (average_memLp hg hs (b n)).toLp (average g (b n))) atTop
      (𝓝 ((average_memLp hg hs b₀).toLp (average g b₀))) := by
  let _ := probability_heatMeasure (τ := 1) one_pos
  have hm : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hs
  let u := fun (a : ℝ × ℝ) (z : Plane) => DomAddAct.mk (shift a z) +ᵥ hm.toLp g
  let F := fun (n : ℕ) (z : Plane) => edist (u (b n) z) (u b₀ z) ^ (2 : ℝ)
  have hmeas (n : ℕ) : Measurable (F n) := by
    have hu (a : ℝ × ℝ) : Continuous (u a) :=
      (translation_continuous hm).comp (continuous_shift a)
    exact (ENNReal.continuous_rpow_const.comp ((hu (b n)).edist (hu b₀))).measurable
  let M := ENNReal.ofReal (‖hm.toLp g‖ + ‖hm.toLp g‖) ^ (2 : ℝ)
  have hbound (n : ℕ) (z : Plane) : F n z ≤ M := by
    unfold F M
    rw [Lp.edist_dist]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply ENNReal.ofReal_le_ofReal
    simpa only [u, DomAddAct.norm_vadd_Lp] using dist_le_norm_add_norm (u (b n) z) (u b₀ z)
  have hfin : (∫⁻ _ : Plane, M ∂heatMeasure 1) ≠ ⊤ := by
    simp only [lintegral_const, measure_univ, mul_one]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      ENNReal.ofReal_ne_top).ne
  have hpoint (z : Plane) : Tendsto (fun n => F n z) atTop (𝓝 0) := by
    have hc : Continuous (fun a => shift a z) := by unfold shift; fun_prop
    have hu : Tendsto (fun n => u (b n) z) atTop (𝓝 (u b₀ z)) :=
      (translation_continuous hm).continuousAt.tendsto.comp (hc.continuousAt.tendsto.comp hb)
    simpa only [edist_self, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
      (hu.edist (tendsto_const_nhds (x := u b₀ z))).ennrpow_const (2 : ℝ)
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := heatMeasure 1)
    (f := fun _ => 0) (fun _ => M) hmeas (fun n => ae_of_all _ (hbound n)) hfin
    (ae_of_all _ hpoint)
  have hroot := hlim.ennrpow_const (1/2 : ℝ)
  rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] at hroot
  apply tendsto_iff_edist_tendsto_0.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot
    (fun _ => zero_le) fun n => ?_
  rw [Lp.edist_toLp_toLp]
  exact average_difference_le hg hs hm (b n) b₀

private theorem drift_mem {h : Speed} (hh : Monotone h ∧ ∀ t, h t ∈ Icc 0 1)
    (t : ℝ) (hτ : 0 ≤ τ) : (∫ s in t-τ..t, h s) ∈ Icc 0 τ := by
  have hle : t - τ ≤ t := sub_le_self _ hτ
  refine ⟨intervalIntegral.integral_nonneg_of_forall hle (fun s => (hh.2 s).1), ?_⟩
  calc
    _ ≤ ∫ _ in t-τ..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hle hh.1.intervalIntegrable
        intervalIntegrable_const (fun s _ => (hh.2 s).2)
    _ = τ := by simp [intervalIntegral.integral_const]

/-- Every sequence of free adjoint samples has a strongly convergent L²
subsequence. No fixed drift or terminal time is required. The pair of elapsed
time and drift displacement stays in the compact square [0,k] × [0,k]. -/
theorem free_subseq {k : ℝ} {h : ℕ → Speed}
    (hh : ∀ n, Monotone (h n) ∧ ∀ t, h n t ∈ Icc 0 1) (t : ℕ → ℝ)
    (τ : ℕ → Icc (0 : ℝ) k) (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (x₀ : ℕ → Vanish.L2Plane) (u : Vanish.L2Plane),
      (∀ j, ⇑(x₀ j) =ᵐ[volume] freeAdjoint (h (s j)) (t (s j)) (τ (s j)) g) ∧
      Tendsto x₀ atTop (𝓝 u) := by
  let b : ℕ → ℝ × ℝ := fun n => (τ n, ∫ r in t n - τ n..t n, h n r)
  have hb (n : ℕ) : b n ∈ Icc (0 : ℝ) k ×ˢ Icc (0 : ℝ) k := by
    have hd := drift_mem (hh n) (t n) (τ n).property.1
    exact ⟨(τ n).property, hd.1, hd.2.trans (τ n).property.2⟩
  obtain ⟨b₀, _, s, hmono, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hb
  refine ⟨s, hmono, _, _, ?_, average_tendsto hg hs hlim⟩
  intro j
  rw [free_eq_average g _ _ (τ (s j)).property.1]
  exact (average_memLp hg hs (b (s j))).coeFn_toLp

/-- A bounded sequence of extended fields has a subsequence converging weakly
in L². Apply sequential Banach–Alaoglu to the Riesz representatives. -/
theorem weak_subseq {f : ℕ → Field} {C : ℝ≥0∞} (hC : C < ⊤)
    (hf : ∀ n, eLpNorm (f n) 2 volume ≤ C) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (x : ℕ → Vanish.L2Plane) (u : Vanish.L2Plane),
      (∀ j, ⇑(x j) =ᵐ[volume] f (s j)) ∧
      ∀ y : Vanish.L2Plane, Tendsto (fun j => inner ℝ (x j) y) atTop (𝓝 (inner ℝ u y)) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by finiteness⟩
  have hm (n : ℕ) : MemLp (f n) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hf n).trans_lt hC)
  let v : ℕ → Vanish.L2Plane := fun n => (hm n).toLp (f n)
  let w : ℕ → WeakDual ℝ Vanish.L2Plane := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Vanish.L2Plane (v n))
  have hw (n : ℕ) : w n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ Vanish.L2Plane) C.toReal := by
    change InnerProductSpace.toDual ℝ Vanish.L2Plane (v n) ∈
      Metric.closedBall (0 : StrongDual ℝ Vanish.L2Plane) C.toReal
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    unfold v
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hC.ne (hf n)
  obtain ⟨l, _, s, hmono, hlim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ Vanish.L2Plane 0 C.toReal hw
  refine ⟨s, hmono, v ∘ s, (InnerProductSpace.toDual ℝ Vanish.L2Plane).symm
    (WeakDual.toStrongDual l), fun j => (hm (s j)).coeFn_toLp, ?_⟩
  intro y
  rw [InnerProductSpace.toDual_symm_apply]
  exact WeakDual.tendsto_iff_forall_eval_tendsto.mp hlim y

end Finn.Adjoint
