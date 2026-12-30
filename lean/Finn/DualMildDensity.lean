-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildOperator

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! A single domain assumption suffices for all terminal data.
Project in the Hilbert space onto the closure of compact solenoidal
tests. No compatibility of this auxiliary projection with the operator
representatives needs to be assumed. -/

variable {Ω : Set Plane} {f g : Field}

/-- Standard L² density on the fluid domain, with the zero normal
component encoded by Solenoidal. -/
def Density (Ω : Set Plane) : Prop :=
  ∀ u : Field, Datum Ω u → ∃ q : ℕ → Field, (∀ n, Probe Ω (q n)) ∧
    Tendsto (fun n => eLpNorm (q n - u) 2 (dx Ω)) atTop (𝓝 0)

theorem Probe.sub (hf : Probe Ω f) (hg : Probe Ω g) : Probe Ω (f-g) := by
  refine ⟨⟨hf.1.1.sub hg.1.1, hf.1.2.1.sub hg.1.2.1,
    (tsupport_sub _ _).trans (union_subset hf.1.2.2 hg.1.2.2)⟩, fun y => ?_⟩
  have hd := fderiv_sub (hf.1.1.differentiable (by simp) y)
    (hg.1.1.differentiable (by simp) y)
  suffices divV (f-g) y = divV f y - divV g y by rw [this, hf.2, hg.2, sub_self]
  rw [divV, divV, divV, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Dx, hd]
  rfl

theorem Probe.smul (hf : Probe Ω f) (c : ℝ) : Probe Ω (c • f) := by
  have ht : tsupport (c • f) ⊆ tsupport f := tsupport_smul_subset_right (fun _ => c) f
  refine ⟨⟨hf.1.1.const_smul c, hf.1.2.1.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hf.1.2.2⟩, fun y => ?_⟩
  suffices divV (c • f) y = c * divV f y by rw [this, hf.2, mul_zero]
  rw [divV, divV, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Dx, fderiv_const_smul (hf.1.1.differentiable (by simp) y)]
  rfl

private def tests (Ω : Set Plane) : Submodule ℝ (Lp Vec 2 (dx Ω)) where
  carrier := {x | ∃ (g : Field) (hg : Probe Ω g), (smooth_mem hg.1).toLp g = x}
  zero_mem' := by
    have h0 : Probe Ω 0 := ⟨⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
      by intro y; simp [divV, Dx]⟩
    exact ⟨0, h0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    have ha : Probe Ω (f+g) := by simpa using hf.sub (hg.smul (-1))
    exact ⟨_, ha, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl⟩
    exact ⟨_, hf.smul c, rfl⟩

private theorem density_mem (hd : Density Ω) (hf : Datum Ω f) :
    hf.1.toLp f ∈ (tests Ω).topologicalClosure := by
  obtain ⟨q,hq,ht⟩ := hd f hf
  have hm := fun n => smooth_mem (hq n).1
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' q hm f hf.1).mpr ht
  exact mem_closure_of_tendsto hl
    (Eventually.of_forall fun n => (show (hm n).toLp (q n) ∈ tests Ω from ⟨_,hq n,rfl⟩))

private theorem pairing_toLp (hf : MemLp f 2 (dx Ω)) (hg : MemLp g 2 (dx Ω)) :
    pairing Ω f g = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hy hy'
  rw [hy,hy']

theorem pairing_comm (Ω : Set Plane) (f g : Field) : pairing Ω f g = pairing Ω g f :=
  integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

/-- Hilbert space criterion for compact solenoidal density. -/
theorem density_of_annihilator
    (ht : ∀ g : Field, MemLp g 2 (dx Ω) →
      (∀ q : Field, Probe Ω q → pairing Ω q g = 0) →
      ∀ f : Field, Datum Ω f → pairing Ω f g = 0) : Density Ω := by
  intro f hf
  have hcl : hf.1.toLp f ∈ (tests Ω).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro x hx
    have hm := Lp.memLp x
    have he (q : Field) (hq : Probe Ω q) : pairing Ω q x = 0 := by
      rw [pairing_toLp (smooth_mem hq.1) hm, Lp.toLp_coeFn]
      exact hx _ ⟨q,hq,rfl⟩
    have hz := ht x hm he f hf
    rw [pairing_toLp hf.1 hm, Lp.toLp_coeFn, real_inner_comm] at hz
    exact hz
  change hf.1.toLp f ∈ closure (tests Ω : Set (Lp Vec 2 (dx Ω))) at hcl
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hcl
  change ∀ n, ∃ (q : Field) (hq : Probe Ω q), (smooth_mem hq.1).toLp q = u n at hu
  choose q hq he using hu
  refine ⟨q,hq,?_⟩
  rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' q (fun n => smooth_mem (hq n).1) f hf.1]
  simpa only [he] using hl

/-- Approximate the solenoidal part of an arbitrary test. The sequence
depends only on the test and works for every solenoidal L² field. -/
theorem approximate (hd : Density Ω) (hg : MemLp g 2 (dx Ω)) :
    ∃ (w : Field) (q : ℕ → Field), eLpNorm w 2 (dx Ω) ≤ eLpNorm g 2 (dx Ω) ∧
      (∀ n, Probe Ω (q n)) ∧
      Tendsto (fun n => eLpNorm (q n - w) 2 (dx Ω)) atTop (𝓝 0) ∧
      ∀ f : Field, Datum Ω f →
        Tendsto (fun n => pairing Ω f (q n)) atTop (𝓝 (pairing Ω f g)) := by
  let S := (tests Ω).topologicalClosure
  let x := hg.toLp g
  let w := S.starProjection x
  have hw : w ∈ closure (tests Ω : Set (Lp Vec 2 (dx Ω))) :=
    S.starProjection_apply_mem x
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hw
  change ∀ n, ∃ (q : Field) (hq : Probe Ω q), (smooth_mem hq.1).toLp q = u n at hu
  choose q hq he using hu
  have hm := Lp.memLp w
  have hlim : Tendsto (fun n => eLpNorm (q n - ⇑w) 2 (dx Ω)) atTop (𝓝 0) := by
    rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' q (fun n => smooth_mem (hq n).1) _ hm]
    simpa only [he, Lp.toLp_coeFn] using hl
  have hle : eLpNorm (⇑w) 2 (dx Ω) ≤ eLpNorm g 2 (dx Ω) := by
    apply (ENNReal.toReal_le_toReal hm.eLpNorm_ne_top hg.eLpNorm_ne_top).mp
    rw [← Lp.norm_toLp _ hm, ← Lp.norm_toLp _ hg, Lp.toLp_coeFn]
    exact S.norm_starProjection_apply_le x
  refine ⟨w,q,hle,hq,hlim,fun f hf => ?_⟩
  have hpair : pairing Ω f g = pairing Ω f w := by
    rw [pairing_toLp hf.1 hg, pairing_toLp hf.1 hm, Lp.toLp_coeFn]
    exact (congrArg (fun y => inner ℝ y x)
      (Submodule.starProjection_eq_self_iff.mpr (density_mem hd hf))).symm.trans
        (S.inner_starProjection_left_eq_right _ x)
  rw [hpair, pairing_comm Ω f w]
  exact (pairing_limit (fun n => smooth_mem (hq n).1) hm hf.1 hlim).congr
    fun n => pairing_comm Ω _ _

end Finn.DualMild
