-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteCore
public import Finn.ReverseFlowTransfer

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteGlue

open EnergyTest

/-! Finite zero-data solutions agree on every time slice of their common
interval. We select representatives on countably many time strips, keeping
the spatial gradient of each finite solution on its own interval. -/

variable {K Ω : Set Plane} {a k r t : ℝ} {h : Speed} {u v b : Flow} {F G H : Stress}

private structure Local (Ω : Set Plane) (h : Speed) (b : Flow) (F : Stress)
    (k : ℝ) (u : Flow) (G : Stress) : Prop where
  initial : u 0 = 0
  adm : Admissible Ω k u G
  eqn : Forced Ω k h u b F

private theorem Local.shorten (hu : Local Ω h b F k u G) (hr : r ≤ k) :
    Local Ω h b F r u G := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have ht : volume.restrict (Ioo 0 r) ≤ volume.restrict (Ioo 0 k) :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo_right hr)
  have hc : cylinder Ω r ≤ cylinder Ω k := Measure.prod_mono ht le_rfl
  have hs : Icc (0 : ℝ) r ⊆ Icc 0 k := Icc_subset_Icc_right hr
  refine ⟨hu.initial, ⟨hu.adm.meas.mono_measure hc, ?_, hu.adm.grad.mono_measure hc,
    ae_mono ht hu.adm.trace, fun s hmem => hu.adm.sol s (hs hmem),
    fun f hf => (hu.adm.weak f hf).mono hs⟩, ?_⟩
  · exact lt_of_le_of_lt (iSup₂_le fun s hmem =>
      le_biSup (fun x => eLpNorm (u x) 2 (dx Ω)) (hs hmem)) hu.adm.bounded
  · intro φ hφ
    exact hu.eqn φ ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans
      (prod_mono_left (Ioo_subset_Ioo_right hr)), hφ.2.2.2⟩

private theorem homogeneous (hu : Forced Ω k h u b F) (hv : Forced Ω k h v b F) :
    Forced Ω k h (u - v) 0 0 := by
  intro φ hφ
  have he : density h (u - v) 0 0 φ = density h u b F φ - density h v b F φ := by
    funext p
    simp [density, inner_sub_left, pair]
  rw [he]
  simpa only [sub_self, LiftMild.Work] using LiftMild.Work.sub (hu φ hφ) (hv φ hφ)

/-- With zero forcing the kinetic energy plus dissipation is bounded by
the initial energy, including at the final time. -/
private theorem unique (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hk : 0 < k) (hu : Local (exterior K a) h b F k u G)
    (hv : Local (exterior K a) h b F k v H) (ht : t ∈ Icc 0 k) :
    u t =ᵐ[dx (exterior K a)] v t := by
  have hd (s : ℝ) : |h s| ≤ 1 := by
    rw [abs_of_nonneg (hh.2 s).1]
    exact (hh.2 s).2
  have hadm := hu.adm.sub hv.adm
  have he := Finn.testing hK a ha k hk h hh.1 hd (u - v) 0 0 (G - H) hadm
    MemLp.zero MemLp.zero (homogeneous hu.eqn hv.eqn) t ht
  have hb := tested_bound hadm ht he (c := 0) ENNReal.zero_ne_top (fun _ _ => 0) (by
    intro s y
    simp only [rate, Pi.zero_apply, pair, inner_zero_left, Finset.sum_const_zero,
      zero_mul, zero_add, sub_zero]
    apply le_of_eq
    rw [ENNReal.ofReal_eq_zero]
    linarith [sq_nonneg (matrixSize ((G - H) s y))])
  have hz : kinetic (exterior K a) (u - v) t = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa [kinetic, hu.initial, hv.initial] using (le_self_add.trans hb)
  unfold kinetic at hz
  have heq := (eLpNorm_eq_zero_iff two_ne_zero).mp (eq_zero_of_pow_eq_zero hz)
  filter_upwards [heq] with y hy
  exact sub_eq_zero.mp hy

private def glue (U : ℝ → Flow) : Flow :=
  fun t => if 0 < t then U (⌊t⌋₊ + 1) t else 0

variable {U : ℝ → Flow} {D : ℝ → Stress}

/-- Joint measurability uses the actual representatives on the countably
many strips. Slice-wise a.e. equality alone would not give it. -/
private theorem joint (hu : ∀ k > 0, Local Ω h b F k (U k) (D k)) :
    AEStronglyMeasurable (Function.uncurry (glue U)) (volume.prod (dx Ω)) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let A := {p : ℝ × Plane | p.1 ≤ 0}
  let S := fun n : ℕ => {p : ℝ × Plane | 0 < p.1 ∧ ⌊p.1⌋₊ = n}
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_eq_fun measurable_fst.nat_floor measurable_const)
  have cover : A ∪ ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun p => ?_
    rcases le_or_gt p.1 0 with hp | hp
    · exact Or.inl hp
    · exact Or.inr (mem_iUnion.mpr ⟨_, hp, rfl⟩)
  rw [← Measure.restrict_univ (μ := volume.prod (dx Ω)), ← cover,
    aestronglyMeasurable_union_iff, aestronglyMeasurable_iUnion_iff]
  constructor
  · refine (aestronglyMeasurable_const (b := (0 : Vec))).congr ?_
    filter_upwards [ae_restrict_mem hA] with p hp
    simp [Function.uncurry, glue, not_lt.mpr (show p.1 ≤ 0 from hp)]
  · intro n
    have hs : S n ⊆ Ioo 0 ((n : ℝ) + 1) ×ˢ (univ : Set Plane) := by
      intro p hp
      refine ⟨⟨hp.1, ?_⟩, mem_univ _⟩
      rw [← hp.2]
      exact Nat.lt_floor_add_one _
    have hm := (hu (n + 1) (by positivity)).adm.meas
    rw [EnergyTest.cylinder, Measure.restrict_prod_eq_prod_univ] at hm
    refine (hm.mono_measure (Measure.restrict_mono_set _ hs)).congr ?_
    filter_upwards [ae_restrict_mem (hS n)] with p hp
    simp [Function.uncurry, glue, hp.1, hp.2]

private theorem agree (hK : Body K) (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hu : ∀ k > 0, Local (exterior K a) h b F k (U k) (D k)) (hk : 0 < k)
    (ht : t ∈ Icc 0 k) : U k t =ᵐ[dx (exterior K a)] glue U t := by
  rcases ht.1.eq_or_lt with he | ht'
  · subst t
    simp [glue, (hu k hk).initial]
  rw [glue, ite_eq_left ht']
  exact unique hK ha hh ht' ((hu k hk).shorten ht.2)
    ((hu (⌊t⌋₊ + 1) (by positivity)).shorten (Nat.lt_floor_add_one t).le)
    (right_mem_Icc.mpr ht'.le)

/-- Outside the test interval the adjoint vanishes. Freezing the speed at
the evaluation time lets us use the support lemma for continuous speeds. -/
private theorem forced_congr (hu : Forced Ω k h u b F)
    (he : Function.uncurry u =ᵐ[cylinder Ω k] Function.uncurry v) :
    Forced Ω k h v b F := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [EnergyTest.cylinder, Measure.restrict_prod_eq_prod_univ] at he
  intro φ hφ
  have hd : density h u b F φ =ᵐ[volume.prod (dx Ω)] density h v b F φ := by
    filter_upwards [(ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).mp he]
      with p hp
    by_cases ht : p.1 ∈ Ioo 0 k
    · have hx : u p.1 p.2 = v p.1 p.2 := hp ⟨ht, mem_univ _⟩
      rw [density, density, hx]
    · have hz : deriv (fun s => φ s p.2) p.1 + h p.1 • Dx 0 (φ p.1) p.2 +
          lap (φ p.1) p.2 = 0 :=
        congrFun (((MildWeak.smooth_of_test hφ).adj (h := fun _ => h p.1)
          continuous_const).zero ht) p.2
      simp only [density, hz, inner_zero_right]
  obtain ⟨hi, hi'⟩ := hu φ hφ
  exact ⟨hi.congr hd, (integral_congr_ae hd.symm).trans hi'⟩

private theorem regular (h0 : ∀ t ≤ 0, u t = 0)
    (hm : AEStronglyMeasurable (Function.uncurry u) (volume.prod (dx Ω)))
    (hu : ∀ k > 0, Admissible Ω k u (D k)) : LiftMild.Regular Ω u := by
  have h (t : ℝ) (ht : 0 ≤ t) := hu (t + 1) (ht.trans_lt (lt_add_one t))
  refine ⟨h0, hm, ⟨fun t ht => (h t ht).mem ⟨ht, (lt_add_one _).le⟩, ?_⟩, ?_, ?_⟩
  · intro f hf t ht
    apply ((h t ht).weak f hf t ⟨ht, (lt_add_one _).le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)))
  · intro t
    rcases le_total 0 t with ht | ht
    · exact (h t ht).sol t ⟨ht, (lt_add_one _).le⟩
    · rw [h0 t ht]
      intro φ _
      simp
  · intro k hk
    have ha := hu k hk
    exact ⟨ha.meas, ha.bounded, D k, ha.grad, ha.trace⟩

/-- Finite-interval existence with homogeneous initial data yields a
half-line solver for arbitrary locally square-integrable loads. -/
theorem solver {K : Set Plane} (hK : Body K)
    (hex : ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ (k : ℝ), 0 < k →
      ∀ (h : Speed), MeasurableSpeed h → ∀ (b : Flow) (F : Stress),
        let Ω := exterior K a
        MemLp (Function.uncurry b) 2 (cylinder Ω k) →
        MemLp (Function.uncurry F) 2 (cylinder Ω k) →
        ∃ (u : Flow) (G : Stress), u 0 = 0 ∧ Admissible Ω k u G ∧ Forced Ω k h u b F) :
    LiftMild.Solver K := by
  intro a ha h hh b F Ω hb hF
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hs (k : ℝ) (hk : 0 < k) : ∃ u G, Local Ω h b F k u G := by
    obtain ⟨u, G, h0, hA, he⟩ := hex a ha k hk h hh b F (hb k hk) (hF k hk)
    exact ⟨u, G, h0, hA, he⟩
  choose! U D hu using hs
  have hm := joint hu
  have hm' (k : ℝ) : AEStronglyMeasurable (Function.uncurry (glue U)) (cylinder Ω k) :=
    hm.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have he (k : ℝ) (hk : 0 < k) (t : ℝ) (ht : t ∈ Icc 0 k) :
      U k t =ᵐ[dx Ω] glue U t := agree hK ha hh hu hk ht
  refine ⟨glue U, regular (D := D) (fun t ht => by simp [glue, not_lt.mpr ht]) hm
    (fun k hk => ReverseFlow.admissible_congr (hu k hk).adm (hm' k) (he k hk)), ?_⟩
  intro φ hφ
  obtain ⟨k, hk, ht⟩ := LiftMild.window_pos hφ
  have hp := ReverseFlow.product_eq (hu k hk).adm.meas (hm' k)
    (fun t hmem => he k hk t (Ioo_subset_Icc_self hmem))
  exact forced_congr (hu k hk).eqn hp φ ht

end Finn.FiniteGlue
