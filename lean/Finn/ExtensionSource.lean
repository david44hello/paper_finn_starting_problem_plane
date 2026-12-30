-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ExtensionHeat
public import Finn.Split

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

/-! ## Lemma 9. The stress on all of space-time

Both time intervals are open. The cutoff stress is extended by zero
through the body, since the energy datum controls f only on the fluid.
-/

/-- The regular force ζ f on the fluid time cylinder, zero elsewhere. -/
def forward (Ω : Set Plane) (T : ℝ) (ζ : Plane → ℝ) (f : Stress) : Stress :=
  fun t y => (Ioo 0 T ×ˢ Ω).indicator (fun p => ζ p.2 • f p.1 p.2) (t, y)

/-- At negative times use −2 ∇V₂. At all other times use the regular force. -/
def source (Ω : Set Plane) (T : ℝ) (ζ : Plane → ℝ) (f : Stress) (u : Field) : Stress :=
  fun t y => if t < 0 then past u t y else forward Ω T ζ f t y

variable {Ω : Set Plane} {T : ℝ} {ζ : Plane → ℝ} {f : Stress} {u : Field}

theorem source_neg (ht : t < 0) (y : Plane) :
    source Ω T ζ f u t y = (-2 : ℝ) • grad (backward u t) y := by
  simp [source, ht, past]

theorem source_pos (ht : t ∈ Ioo 0 T) (hy : y ∈ Ω) :
    source Ω T ζ f u t y = ζ y • f t y := by
  rw [source, ite_eq_right ht.1.not_gt, forward,
    indicator_of_mem (show (t,y) ∈ Ioo 0 T ×ˢ Ω from ⟨ht,hy⟩)]

theorem source_zero (hT : 0 < T) (ht : T ≤ t) (y : Plane) :
    source Ω T ζ f u t y = 0 := by
  rw [source, ite_eq_right (hT.trans_le ht).not_gt, forward, indicator_of_notMem]
  exact fun h => ht.not_gt h.1.2

theorem forward_measurable (hΩ : MeasurableSet Ω) (hζ : Measurable ζ)
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω))) :
    AEStronglyMeasurable (Function.uncurry (forward Ω T ζ f)) volume := by
  apply (aestronglyMeasurable_indicator_iff (measurableSet_Ioo.prod hΩ)).mpr
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (hζ.comp measurable_snd).aestronglyMeasurable.smul hf.aestronglyMeasurable

theorem source_measurable (hΩ : MeasurableSet Ω) (hζ : Measurable ζ)
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω)))
    (hu : MemLp u 2 volume) :
    AEStronglyMeasurable (Function.uncurry (source Ω T ζ f u)) volume := by
  have h : Function.uncurry (source Ω T ζ f u) =
      (Iio (0 : ℝ) ×ˢ univ).indicator (Function.uncurry (past u)) +
      Function.uncurry (forward Ω T ζ f) := by
    ext1 ⟨t, y⟩
    by_cases ht : t < 0
    · simp [Function.uncurry, source, ht, forward, ht.not_gt]
    · simp [Function.uncurry, source, ht]
  rw [h]
  exact ((aestronglyMeasurable_indicator_iff (measurableSet_Iio.prod MeasurableSet.univ)).mpr
    (past_measurable hu)).add (forward_measurable hΩ hζ hf)

/-- Spatial mass of the regular stress, including the zero extension in time. -/
theorem forward_slice (hΩ : MeasurableSet Ω) (T : ℝ) (ζ : Plane → ℝ) (f : Stress) (t : ℝ) :
    (∫⁻ y, ENNReal.ofReal (matrixSize (forward Ω T ζ f t y) ^ 2)) =
      (Ioo 0 T).indicator (fun s =>
        ∫⁻ y, ENNReal.ofReal (ζ y ^ 2 * matrixSize (f s y) ^ 2) ∂dx Ω) t := by
  by_cases ht : t ∈ Ioo 0 T
  · rw [indicator_of_mem ht, dx, ← lintegral_indicator hΩ]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy, forward, indicator_of_mem (show (t,y) ∈ Ioo 0 T ×ˢ Ω from
        ⟨ht,hy⟩), matrixSize_smul_sq]
    · simp [forward, hy, matrixSize]
  · have h0 (y : Plane) : forward Ω T ζ f t y = 0 :=
      indicator_of_notMem (show (t,y) ∉ Ioo 0 T ×ˢ Ω from fun h => ht h.1) _
    rw [indicator_of_notMem ht]
    simp [h0, matrixSize]

theorem forward_energy_le (hΩ : MeasurableSet Ω) (hb : ∀ y ∈ Ω, |ζ y| ≤ 1)
    (T : ℝ) (f : Stress) :
    (∫⁻ t, ∫⁻ y, ENNReal.ofReal (matrixSize (forward Ω T ζ f t y) ^ 2)) ≤
      ∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (matrixSize (f t y) ^ 2) ∂dx Ω := by
  simp_rw [forward_slice hΩ]
  rw [lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun t => setLIntegral_mono' hΩ fun y hy => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hb y hy))

/-- Exact addition of the two Euclidean matrix energies. -/
theorem source_energy (hΩ : MeasurableSet Ω) (he : HeatEnergy u)
    (T : ℝ) (ζ : Plane → ℝ) (f : Stress) :
    (∫⁻ t, ∫⁻ y, ENNReal.ofReal (matrixSize (source Ω T ζ f u t y) ^ 2)) =
      2 * eLpNorm u 2 volume ^ 2 +
        ∫⁻ t, ∫⁻ y, ENNReal.ofReal (matrixSize (forward Ω T ζ f t y) ^ 2) := by
  rw [← lintegral_add_compl _ (measurableSet_Iio (a := (0 : ℝ))), ← past_energy he]
  congr 1
  · exact setLIntegral_congr_fun measurableSet_Iio fun t ht => by
      simp only [source, ite_eq_left (mem_Iio.mp ht)]
  · calc
      _ = ∫⁻ t in (Iio (0 : ℝ))ᶜ, ∫⁻ y, ENNReal.ofReal
            (matrixSize (forward Ω T ζ f t y) ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_Iio.compl fun t ht => ?_
          simp only [source, ite_eq_right (show ¬ t < 0 from ht)]
      _ = _ := by
          simp_rw [forward_slice hΩ]
          rw [lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_self_of_subset_left (show Ioo 0 T ⊆ (Iio 0)ᶜ from fun _ ht => ht.1.not_gt)]

/-- Comparison with the actual norm used by the whole-space potential. -/
theorem stress_sq_le {G : Stress}
    (hG : AEStronglyMeasurable (Function.uncurry G) volume) :
    eLpNorm (Function.uncurry G) 2 volume ^ 2 ≤
      ∫⁻ t, ∫⁻ y, ENNReal.ofReal (matrixSize (G t y) ^ 2) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hG
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [h, Measure.volume_eq_prod, lintegral_prod _ (hG.eNorm.pow_const (2 : ℕ))]
  refine lintegral_mono fun t => lintegral_mono fun y => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_le_matrixSize _) 2)

/-- The positive-time stress costs at most the input forcing energy. -/
theorem forward_sq_le (hΩ : MeasurableSet Ω) (hζ : Measurable ζ) (hb : ∀ y ∈ Ω, |ζ y| ≤ 1)
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω))) :
    eLpNorm (Function.uncurry (forward Ω T ζ f)) 2 volume ^ 2 ≤
      ∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (matrixSize (f t y) ^ 2) ∂dx Ω :=
  (stress_sq_le (forward_measurable hΩ hζ hf)).trans (forward_energy_le hΩ hb T f)

/-- A finite squared upper bound gives actual L² membership. -/
private theorem memLp_of_sq {G : Stress}
    (h : eLpNorm (Function.uncurry G) 2 volume ^ 2 < ⊤) :
    MemLp (Function.uncurry G) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  refine lt_top_iff_ne_top.mpr fun ht => ?_
  simp [ht] at h

theorem forward_memLp (hΩ : MeasurableSet Ω) (hζ : Measurable ζ) (hb : ∀ y ∈ Ω, |ζ y| ≤ 1)
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω))) :
    MemLp (Function.uncurry (forward Ω T ζ f)) 2 volume := by
  have h0 : MemLp (0 : Field) 2 (dx Ω) := MemLp.zero
  have hfin := (ENNReal.add_lt_top.mp (Disc.inputMass_lt_top h0 hf)).2
  exact memLp_of_sq ((forward_sq_le hΩ hζ hb hf).trans_lt hfin)

/-- The two contributions to the source norm retain separate coefficients. -/
theorem source_sq_le (hΩ : MeasurableSet Ω) (hζ : Measurable ζ) (hb : ∀ y ∈ Ω, |ζ y| ≤ 1)
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω)))
    (hu : MemLp u 2 volume) (he : HeatEnergy u) :
    eLpNorm (Function.uncurry (source Ω T ζ f u)) 2 volume ^ 2 ≤
      2 * eLpNorm u 2 volume ^ 2 +
        ∫⁻ t in Ioo 0 T, ∫⁻ y, ENNReal.ofReal (matrixSize (f t y) ^ 2) ∂dx Ω := by
  refine (stress_sq_le (source_measurable hΩ hζ hf hu)).trans ?_
  rw [source_energy hΩ he]
  exact add_le_add le_rfl (forward_energy_le hΩ hb T f)

/-- A uniform bound C for the initial cutoff operator yields the squared
coefficient max(2 C², 1) for the extended source. -/
theorem source_bound {K : Set Plane} {P : EnergyData} {C D : ℝ}
    (hΩ : MeasurableSet (exterior K P.a)) (hP : P.Valid K)
    (hζ : Measurable ζ) (hb : ∀ y ∈ exterior K P.a, |ζ y| ≤ 1)
    (hu : MemLp u 2 volume) (he : HeatEnergy u)
    (hC : 0 ≤ C) (hi : eLpNorm u 2 volume ≤ ENNReal.ofReal C * eLpNorm P.z₀ 2 (dx (exterior K P.a)))
    (hD : 2 * C ^ 2 ≤ D) (h1 : 1 ≤ D) :
    let G := source (exterior K P.a) P.T ζ P.f u
    MemLp (Function.uncurry G) 2 volume ∧
      eLpNorm (Function.uncurry G) 2 volume ^ 2 ≤ ENNReal.ofReal D * Split.budget K P := by
  let G := source (exterior K P.a) P.T ζ P.f u
  have hf := hP.2.2.2.2.1
  have bound : eLpNorm (Function.uncurry G) 2 volume ^ 2 ≤ ENNReal.ofReal D * Split.budget K P := by
    refine (source_sq_le hΩ hζ hb hf hu he).trans ?_
    rw [Split.budget, inputMass, mul_add]
    refine add_le_add ((mul_le_mul_right (pow_le_pow_left hi 2) 2).trans ?_) ?_
    · have hd := ENNReal.ofReal_le_ofReal hD
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hC] at hd
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_left hd _
    · exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal h1)
  exact ⟨memLp_of_sq
    (bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Disc.valid_mass_lt_top hP).2)), bound⟩

end Finn.Extension
