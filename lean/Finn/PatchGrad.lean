-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PatchGrad

private theorem cylinder_restrict (Ω : Set Plane) (s : Set ℝ) :
    (volume.restrict s).prod (dx Ω) =
      ((volume : Measure ℝ).prod (dx Ω)).restrict (Prod.fst ⁻¹' s) := by
  let : SigmaFinite (dx Ω) := by
    unfold dx
    infer_instance
  have h : (volume.restrict s).prod ((dx Ω).restrict univ) =
      ((volume : Measure ℝ).prod (dx Ω)).restrict (s ×ˢ (univ : Set Plane)) := by
    simp only [Measure.prod_restrict]
  rw [Measure.restrict_univ] at h
  have he : (Prod.fst ⁻¹' s : Set (ℝ × Plane)) = s ×ˢ (univ : Set Plane) := by
    ext p
    simp
  rw [he]
  exact h

private theorem patch_memLp (Ω : Set Plane) (H : ℕ → Stress)
    (hH : ∀ n : ℕ, MemLp (Function.uncurry (H n)) 2
      ((volume.restrict (Ioo 0 ((n : ℝ) + 1))).prod (dx Ω)))
    (T : ℝ) :
    MemLp (Function.uncurry (fun t : ℝ => H ⌊t⌋₊ t)) 2
      ((volume.restrict (Ioo 0 T)).prod (dx Ω)) := by
  classical
  let μ : Measure (ℝ × Plane) := (volume : Measure ℝ).prod (dx Ω)
  let s : ℕ → Set (ℝ × Plane) := fun n =>
    Prod.fst ⁻¹' (Ioo (0 : ℝ) ((n : ℝ) + 1) ∩ Ici (n : ℝ))
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (measurableSet_Ioo.inter measurableSet_Ici).preimage measurable_fst
  let f : ℕ → (ℝ × Plane) → Tensor := fun n =>
    (s n).indicator (Function.uncurry (H n))
  have hf (n : ℕ) : MemLp (f n) 2 μ := by
    change MemLp ((s n).indicator (Function.uncurry (H n))) 2 μ
    rw [memLp_indicator_iff_restrict (hs n).nullMeasurableSet]
    have h := hH n
    rw [cylinder_restrict Ω] at h
    have hsub : s n ⊆ Prod.fst ⁻¹' Ioo (0 : ℝ) ((n : ℝ) + 1) := by
      intro p hp
      exact hp.1
    exact h.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hsum (a : Finset ℕ) :
      MemLp (fun p => ∑ n ∈ a, f n p) 2 μ := by
    induction a using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        have hz := (hf 0).sub (hf 0)
        rw [sub_self] at hz
        exact hz
    | @insert n a hn ih =>
        simp only [Finset.sum_insert hn]
        exact (hf n).add ih
  obtain ⟨N, hN⟩ := exists_nat_gt T
  let S : Set (ℝ × Plane) := Prod.fst ⁻¹' Ioo (0 : ℝ) T
  have hS : MeasurableSet S := measurableSet_Ioo.preimage measurable_fst
  have heq :
      (fun p => ∑ n ∈ Finset.range N, f n p) =ᵐ[μ.restrict S]
        Function.uncurry (fun t : ℝ => H ⌊t⌋₊ t) := by
    filter_upwards [ae_restrict_mem (μ := μ) hS] with p hp
    change p.1 ∈ Ioo (0 : ℝ) T at hp
    have hi : ⌊p.1⌋₊ ∈ Finset.range N :=
      Finset.mem_range.mpr ((Nat.floor_lt hp.1.le).mpr (hp.2.trans hN))
    change (∑ n ∈ Finset.range N, f n p) = H ⌊p.1⌋₊ p.1 p.2
    rw [Finset.sum_eq_single_of_mem _ hi]
    · have hm : p ∈ s ⌊p.1⌋₊ :=
        ⟨⟨hp.1, Nat.lt_floor_add_one p.1⟩, Nat.floor_le hp.1.le⟩
      exact Set.indicator_of_mem hm (Function.uncurry (H ⌊p.1⌋₊))
    · intro n _ hn
      have hm : p ∉ s n := by
        intro h
        change (0 < p.1 ∧ p.1 < (n : ℝ) + 1) ∧ (n : ℝ) ≤ p.1 at h
        have hlo : ¬ ⌊p.1⌋₊ < n := by
          intro hlt
          exact (not_lt_of_ge h.2) ((Nat.floor_lt hp.1.le).mp hlt)
        have hhi : ⌊p.1⌋₊ < n + 1 := by
          apply (Nat.floor_lt hp.1.le).mpr
          rw [Nat.cast_add, Nat.cast_one]
          exact h.1.2
        exact hn (le_antisymm (le_of_not_gt hlo) (Nat.le_of_lt_succ hhi))
      exact Set.indicator_of_notMem hm (Function.uncurry (H n))
  have hsumT : MemLp (fun p => ∑ n ∈ Finset.range N, f n p) 2
      (μ.restrict S) :=
    (hsum (Finset.range N)).mono_measure Measure.restrict_le_self
  rw [cylinder_restrict Ω]
  exact (memLp_congr_ae heq).mp hsumT

theorem global_gradient (Ω : Set Plane) (w : Flow)
    (hw : ∀ T > 0, EnergyClass Ω w T) :
    ∃ G : Stress, (∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ZeroTrace Ω (w t) (G t)) ∧
      ∀ T > 0, MemLp (Function.uncurry G) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω)) := by
  classical
  have hex (n : ℕ) :
      ∃ F : Stress, MemLp (Function.uncurry F) 2
        ((volume.restrict (Ioo 0 ((n : ℝ) + 1))).prod (dx Ω)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) ((n : ℝ) + 1)),
          ZeroTrace Ω (w t) (F t) :=
    (hw ((n : ℝ) + 1) (by positivity)).2.2
  choose H hLp hZ using hex
  let G : Stress := fun t => H ⌊t⌋₊ t
  refine ⟨G, ?_, ?_⟩
  · have hglobal (n : ℕ) :
        ∀ᵐ t : ℝ ∂volume, t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) →
          ZeroTrace Ω (w t) (H n t) := by
      have h := hZ n
      rw [ae_restrict_iff' measurableSet_Ioo] at h
      exact h
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_all_iff.mpr hglobal] with t ht
    intro ht0
    exact ht ⌊t⌋₊ ⟨ht0, Nat.lt_floor_add_one t⟩
  · intro T _
    exact patch_memLp Ω H hLp T

end Finn.PatchGrad
