-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Representation
public import Finn.RepresentationHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open Vorticity FarSource

/-! Passage to the infinite past. Existence of each integral on finite
delay intervals suffices. The estimates on the positive histories prove
absolute integrability in time, with no need for a joint choice of
representatives for the annular coefficients. -/

private def delays (n : ℕ) := Ioo (0 : ℝ) (n+1)

private theorem delays_union : (⋃ n, delays n) = Ioi (0 : ℝ) := by
  ext x
  simp only [mem_iUnion, delays, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n,h,by linarith⟩

variable {K : Set Plane} {P : Trajectory} {J : Kernels} {C : ℝ≥0∞} {t : ℝ} {y : Plane}

private theorem integrates_limit {Ω : Set Plane} {u : ℝ → Field} {a : ℕ → Vec}
    (ha : ∀ k, Integrates (delays k) Ω u (a k)) (hC : C < ⊤)
    {n : ℕ} {f : ℝ → Scalar} (hf : history P.h t n Ω f y < ⊤)
    (hu : ∀ τ, 0 < τ → ∀ z, ‖u τ z‖ₑ ≤ C *
      (ENNReal.ofReal (((radius (argument P t y τ z) + Real.sqrt τ) ^ n)⁻¹) *
        ‖f (t-τ) z‖ₑ)) :
    ∃ b, Integrates (Ioi 0) Ω u b ∧ Tendsto a atTop (𝓝 b) := by
  let g := fun τ => ∫ z, u τ z ∂dx Ω
  have hme : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    rw [← delays_union, aestronglyMeasurable_iUnion_iff]
    exact fun k => (ha k).temporal.aestronglyMeasurable
  have hgi : IntegrableOn g (Ioi 0) := by
    refine ⟨hme, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC hf)
    rw [history, ← lintegral_const_mul' _ _ hC.ne]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [← lintegral_const_mul' _ _ hC.ne]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono (hu τ (mem_Ioi.mp hτ)))
  refine ⟨∫ τ in Ioi 0, g τ, ⟨?_,hgi,rfl⟩, ?_⟩
  · rw [← delays_union, ae_restrict_iUnion_iff]
    exact fun k => (ha k).spatial
  have hmono : Monotone delays := fun _ _ h => Ioo_subset_Ioo le_rfl (by gcongr)
  have hi : IntegrableOn g (⋃ n, delays n) := delays_union.symm ▸ hgi
  have hl := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioo) hmono hi
  rw [← delays_union]
  exact hl.congr fun k => (ha k).value.symm

private theorem term_lt {v : Fin 2 → ℝ≥0∞} (h : (∑ i, v i) < ⊤) (i : Fin 2) :
    v i < ⊤ :=
  (Finset.single_le_sum (f := v) (fun _ _ => bot_le) (Finset.mem_univ i)).trans_lt h

theorem Convolutions.limit {c : Coefficients} {u : ℕ → Vec} {v : Vec}
    (h : ∀ k : ℕ, Convolutions K P c J t y (Ioo 0 (k+1:ℝ)) (u k))
    (hv : Tendsto u atTop (𝓝 v)) (hj : J.Bounds C) (hm : total K P c t y < ⊤) :
    Convolutions K P c J t y (Ioi 0) v := by
  simp only [total, ENNReal.add_lt_top] at hm
  choose a b d ha hb hd he using h
  have h₁ (i : Fin 2) := integrates_limit (fun k => ha k i) hj.finite (term_lt hm.1.1.2 i)
    (by
      intro τ hτ z
      rw [eNorm_smul, mul_comm, ← mul_assoc]
      exact mul_le_mul_left (hj.first i τ hτ _) _)
  have h₂ (i j : Fin 2) := integrates_limit (fun k => hb k i j) hj.finite
    (term_lt (term_lt hm.1.2 i) j)
    (by
      intro τ hτ z
      rw [eNorm_smul, mul_comm, ← mul_assoc]
      exact mul_le_mul_left (hj.second i j τ hτ _) _)
  have h₃ := integrates_limit hd hj.finite hm.2 (by
    intro τ hτ z
    rw [← mul_assoc]
    exact hj.divergence τ hτ _ _)
  choose A hA hla using h₁
  choose B hB hlb using h₂
  obtain ⟨D,hD,hld⟩ := h₃
  refine ⟨A,B,D,hA,hB,hD,tendsto_nhds_unique hv ?_⟩
  have hl₁ := tendsto_finsetSum Finset.univ (fun i _ => hla i)
  have hl₂ := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ => hlb i j))
  exact (((tendsto_const_nhds.add hl₁).add hl₂).add hld).congr (fun k => (he k).symm)

end Finn.Representation
