-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Finn.Compact

/-! ## Lemma 6, strong convergence of the final slices

The three hypotheses of `compactEstimate` are `UniformEight`, `AnnularCompact`
and `WeakZero` for each sequence satisfying `SequenceData`.
-/

/-- The sequences and final times quantified in `CompactEstimate`. -/
structure SequenceData (K : Set Plane) (T : Evolution) (E : Field)
    (P : ℕ → Trajectory) (t : ℕ → ℝ) : Prop where
  solution : ∀ n, (P n).Solution K T E
  shrink : Tendsto (fun n => (P n).a) atTop (𝓝[>] 0)
  bounded : ∃ M : ℝ, ∀ n, (P n).X K ≤ ENNReal.ofReal M
  vanish : Tendsto (fun n => (P n).Z K) atTop (𝓝 0)
  times : ∀ n, t n ∈ (P n).I

/-- Final velocity extended by zero through the obstacle. -/
def slice (K : Set Plane) (P : ℕ → Trajectory) (t : ℕ → ℝ) (n : ℕ) : Field :=
  (exterior K (P n).a).indicator ((P n).v (t n))

def ann (ρ : ℝ) : Set Plane := disk 2 ∩ {y | ρ ≤ radius y}

/-- The one-unit smoothing bound is needed only on the near fluid region. -/
def UniformEight (K : Set Plane) (P : ℕ → Trajectory) (t : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ n, eLpNorm ((P n).v (t n)) 8 (dx (near (exterior K (P n).a))) ≤
    ENNReal.ofReal M

/-- On each fixed annulus every subsequence has a strongly convergent
subsequence. The limit may depend on both the annulus and the extraction. -/
def AnnularCompact (u : ℕ → Field) : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) 2, ∀ σ : ℕ → ℕ, StrictMono σ →
    ∃ (τ : ℕ → ℕ) (w : Field), StrictMono τ ∧ MemLp w 6 (dx (ann ρ)) ∧
      Tendsto (fun j => eLpNorm (u (σ (τ j)) - w) 6 (dx (ann ρ))) atTop (𝓝 0)

/-- Weak convergence against compactly supported L^(4/3) tests. -/
def WeakZero (u : ℕ → Field) : Prop :=
  (∀ n, MemLp (u n) 4 volume) ∧
  ∀ g : Field, HasCompactSupport g → MemLp g (4/3) volume →
    Tendsto (fun n => ∫ y, inner ℝ (u n y) (g y)) atTop (𝓝 0)

/-- All the pairings in `WeakZero` are integrable by Hölder. -/
theorem integrable_pairing {f g : Field} (hf : MemLp f 4 volume)
    (hg : MemLp g (4/3) volume) : Integrable (fun y => inner ℝ (f y) (g y)) := by
  have : ENNReal.HolderTriple 4 (4/3) 1 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num [ENNReal.toReal_div]
  exact (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun y => norm_inner_le_norm _ _)

private theorem measurable_disk (ρ : ℝ) : MeasurableSet (disk ρ) :=
  (isOpen_lt (show Continuous radius by unfold radius; fun_prop) continuous_const).measurableSet

private theorem measurable_ann (ρ : ℝ) : MeasurableSet (ann ρ) :=
  (measurable_disk 2).inter
    (measurableSet_le measurable_const (show Measurable radius by unfold radius; fun_prop))

private theorem disk_subset_square (ρ : ℝ) :
    disk ρ ⊆ Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ := by
  intro y hy
  change Real.sqrt (y.1 ^ 2 + y.2 ^ 2) < ρ at hy
  exact ⟨abs_le.mp ((Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg y.2))).trans hy.le),
    abs_le.mp ((Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg y.1))).trans hy.le)⟩

/-- Enclosure in a square suffices for the sharp power of the radius. -/
theorem volume_disk_le (ρ : ℝ) : volume (disk ρ) ≤ ENNReal.ofReal (2 * ρ) ^ 2 := by
  refine (measure_mono (disk_subset_square ρ)).trans_eq ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, two_mul, sq]

private theorem finite_ann (ρ : ℝ) : IsFiniteMeasure (dx (ann ρ)) := by
  constructor
  rw [dx, Measure.restrict_apply_univ]
  exact ((measure_mono inter_subset_left).trans (volume_disk_le 2)).trans_lt (by finiteness)

/-- Hölder on the part of the small disk in an arbitrary fluid region.
The exponent loss is 1/6 - 1/8 = 1/24 on volume, hence 1/12 on radius. -/
theorem small_ball (f : Field) (s : Set Plane) (ρ : ℝ) :
    eLpNorm f 6 (dx (disk ρ ∩ s)) ≤
      eLpNorm f 8 (dx s) * ENNReal.ofReal (2 * ρ) ^ (1/12 : ℝ) := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (by norm_num : (6 : ℝ≥0∞) ≤ 8) (by norm_num)).trans ?_
  refine mul_le_mul' (eLpNorm_mono_measure f (Measure.restrict_mono_set _ inter_subset_right)) ?_
  rw [dx, Measure.restrict_apply_univ]
  have hvol : volume (disk ρ ∩ s) ≤ ENNReal.ofReal (2 * ρ) ^ 2 :=
    (measure_mono inter_subset_left).trans (volume_disk_le ρ)
  refine (ENNReal.rpow_le_rpow hvol (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Split in the fluid, then enlarge just the outer part after extending by zero.
Measurability of the two representatives suffices even for arbitrary Ω. -/
theorem split_le {f : Field} {Ω : Set Plane} (ρ : ℝ)
    (hf : MemLp f 8 (dx (near Ω))) (hu : MemLp (Ω.indicator f) 4 volume) :
    eLpNorm f 6 (dx (near Ω)) ≤
      eLpNorm f 8 (dx (near Ω)) * ENNReal.ofReal (2 * ρ) ^ (1/12 : ℝ) +
      eLpNorm (Ω.indicator f) 6 (dx (ann ρ)) := by
  have hρ := measurable_disk ρ
  have heq : f =ᵐ[dx (near Ω)] Ω.indicator f := by
    apply (ae_restrict_iff₀ (hf.aestronglyMeasurable.nullMeasurableSet_eq_fun
      hu.aestronglyMeasurable.restrict)).2
    exact Eventually.of_forall fun y hy => (indicator_of_mem hy.1 f).symm
  have hsplit := eLpNorm_add_le (f := (disk ρ).indicator f) (g := (disk ρ)ᶜ.indicator f)
    (μ := dx (near Ω)) (by norm_num : (1 : ℝ≥0∞) ≤ 6)
  rw [indicator_self_add_compl, eLpNorm_indicator_eq_eLpNorm_restrict hρ.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hρ.compl.nullMeasurableSet,
    eLpNorm_congr_ae (ae_restrict_of_ae (s := (disk ρ)ᶜ) heq)] at hsplit
  refine hsplit.trans (add_le_add ?_ ?_)
  · rw [dx, Measure.restrict_restrict hρ]
    exact small_ball f (near Ω) ρ
  · rw [dx, Measure.restrict_restrict hρ.compl]
    apply eLpNorm_mono_measure
    apply Measure.restrict_mono_set
    intro y hy
    exact ⟨hy.2.2, show ρ ≤ radius y from le_of_not_gt hy.1⟩

/-- On finite measure sets convergence in L⁶ implies convergence in L². -/
private theorem tendsto_two {μ : Measure Plane} [IsFiniteMeasure μ]
    {u : ℕ → Field} {w : Field}
    (h : Tendsto (fun j => eLpNorm (u j - w) 6 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (u j - w) 2 μ) atTop (𝓝 0) := by
  have hc : μ univ ^ (1/(2 : ℝ≥0∞).toReal - 1/(6 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h' := ENNReal.Tendsto.mul_const h (Or.inr hc)
  rw [zero_mul] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => zero_le) (fun _ => ?_)
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (by norm_num) (by norm_num)

/-- Testing the whole-plane slices with the extension of an annular field
gives the inner product on the annulus. Both representatives belong to L² there. -/
private theorem inner_eq_test {ρ : ℝ} {f w : Field}
    (hf : MemLp f 2 (dx (ann ρ))) (hw : MemLp w 2 (dx (ann ρ))) :
    inner ℝ (hf.toLp f) (hw.toLp w) =
      ∫ y, inner ℝ (f y) ((ann ρ).indicator w y) := by
  have he : (fun y => inner ℝ (f y) ((ann ρ).indicator w y)) =
      (ann ρ).indicator (fun y => inner ℝ (f y) (w y)) := by
    ext y
    by_cases hy : y ∈ ann ρ <;> simp [hy]
  rw [he, integral_indicator (measurable_ann ρ), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hw.coeFn_toLp] with y hy hy'
  rw [hy, hy']

/-- A strong annular limit of a weakly null subsequence vanishes.
Testing with the limit cut off to the annulus gives its squared L² norm. -/
theorem limit_zero {u : ℕ → Field} {ρ : ℝ} {w : Field} {σ : ℕ → ℕ}
    (hw : WeakZero u) (hσ : StrictMono σ) (hm : MemLp w 6 (dx (ann ρ)))
    (h : Tendsto (fun j => eLpNorm (u (σ j) - w) 6 (dx (ann ρ))) atTop (𝓝 0)) :
    w =ᵐ[dx (ann ρ)] 0 := by
  have := finite_ann ρ
  have hf (j : ℕ) : MemLp (u (σ j)) 2 (dx (ann ρ)) := by
    have hf4 : MemLp (u (σ j)) 4 (dx (ann ρ)) := (hw.1 (σ j)).restrict _
    exact hf4.mono_exponent (by norm_num)
  have hg : MemLp w 2 (dx (ann ρ)) := hm.mono_exponent (by norm_num)
  have hstrong := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf w hg).2 (tendsto_two h)
  have htest : MemLp ((ann ρ).indicator w) (4/3) volume := by
    rw [memLp_indicator_iff_restrict (measurable_ann ρ).nullMeasurableSet]
    exact hm.mono_exponent (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
  have hsupp : HasCompactSupport ((ann ρ).indicator w) := by
    apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-(2 : ℝ)) 2 ×ˢ Icc (-(2 : ℝ)) 2))
    intro y hy
    exact indicator_of_notMem (fun h : y ∈ ann ρ => hy (disk_subset_square 2 h.1)) _
  have hweak := (hw.2 _ hsupp htest).comp hσ.tendsto_atTop
  have hlim := hstrong.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp w))
  simp_rw [inner_eq_test] at hlim
  have hz : inner ℝ (hg.toLp w) (hg.toLp w) = 0 := by
    rw [inner_eq_test]
    exact tendsto_nhds_unique hlim hweak
  exact hg.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp (inner_self_eq_zero.mp hz))

/-- The full sequence tends to zero on every fixed annulus. -/
theorem annular_tendsto {u : ℕ → Field} (hc : AnnularCompact u) (hw : WeakZero u)
    {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 2) :
    Tendsto (fun n => eLpNorm (u n) 6 (dx (ann ρ))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, _, hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨τ, w, hτ, hm, ht⟩ := hc ρ hρ _ hφ
  have hz := limit_zero hw (hφ.comp hτ) hm ht
  refine ⟨φ ∘ τ, ht.congr fun j => ?_⟩
  apply eLpNorm_congr_ae
  filter_upwards [hz] with y hy
  simp [hy]

variable {K : Set Plane} {T : Evolution} {E : Field}

/-- For a compact body the membership part of `WeakZero` already follows
from the solution bound at the selected times. -/
theorem SequenceData.slice_memLp {P : ℕ → Trajectory} {t : ℕ → ℝ}
    (hd : SequenceData K T E P t) (hK : IsCompact K) (n : ℕ) :
    MemLp (slice K P t n) 4 volume := by
  have hm : MeasurableSet (exterior K (P n).a) :=
    (hK.image (show Continuous (fun y : Plane => (P n).a • y) by fun_prop)).measurableSet.compl
  rw [slice, memLp_indicator_iff_restrict hm.nullMeasurableSet,
    memLp_iff_eLpNorm_of_pos (by norm_num)]
  exact (le_biSup (fun s => eLpNorm ((P n).v s) 4 (dx (exterior K (P n).a)))
    (hd.times n)).trans_lt (hd.solution n).2.2.2.2.2.2.1

/-- For a single sequence first choose the disk uniformly in n, then take
n large enough for the complementary annulus. -/
theorem localSix_tendsto {P : ℕ → Trajectory} {t : ℕ → ℝ}
    (h8 : UniformEight K P t) (hc : AnnularCompact (slice K P t))
    (hw : WeakZero (slice K P t)) :
    Tendsto (fun n => (P n).localSix K (t n)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := h8
  have hr : Tendsto (fun ρ : ℝ => ENNReal.ofReal (2 * ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (h0.const_mul 2)
  have hsmall := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
    (ENNReal.ofReal_ne_top (r := M)) (by norm_num : (0 : ℝ) < 1/12)).comp hr
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hhalf := ENNReal.half_pos hε.ne'
  have hpos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioc (0 : ℝ) 2 := Ioc_mem_nhdsGT zero_lt_two
  obtain ⟨ρ, hρ, hρε⟩ := (hpos.and (ENNReal.tendsto_nhds_zero.mp hsmall _ hhalf)).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (annular_tendsto hc hw hρ) _ hhalf] with n hn
  have hf : MemLp ((P n).v (t n)) 8 (dx (near (exterior K (P n).a))) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).2 ((hM n).trans_lt ENNReal.ofReal_lt_top)
  refine (split_le ρ hf (hw.1 n)).trans ?_
  exact (add_le_add ((mul_le_mul_left (hM n) _).trans hρε) hn).trans_eq (ENNReal.add_halves ε)

/-- Strong convergence step of Lemma 6. -/
theorem compactEstimate
    (h8 : ∀ P t, SequenceData K T E P t → UniformEight K P t)
    (hc : ∀ P t, SequenceData K T E P t → AnnularCompact (slice K P t))
    (hw : ∀ P t, SequenceData K T E P t → WeakZero (slice K P t)) :
    CompactEstimate K T E := by
  intro P hP ha hX hZ t ht
  have hd : SequenceData K T E P t := ⟨hP, ha, hX, hZ, ht⟩
  exact localSix_tendsto (h8 P t hd) (hc P t hd) (hw P t hd)

end Finn.Compact
