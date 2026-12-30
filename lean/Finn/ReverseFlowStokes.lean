-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.EnergyTestParts
public import Finn.LiftMildCore
public import Finn.AnnulusBuildStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ReverseFlow

open EnergyTest LiftMild

/-! Start from the zero-data, zero-speed variational problem. The
stationary extension of a smooth datum is a particular solution with
stress minus its gradient. Subtract the zero-data correction. -/

variable {Ω K : Set Plane} {a r : ℝ} {g : Field} {F : Stress}

/-- Only the divergence-source part of the ordinary zero-speed solver
is needed. This condition makes no reference to an evolution family. -/
def ZeroSolver (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ F : Stress,
    let Ω := exterior K a
    (∀ r > 0, MemLp (Function.uncurry F) 2 (cylinder Ω r)) →
    ∃ z : Flow, z 0 = 0 ∧ ∀ r > 0, (∃ G, Admissible Ω r z G) ∧ Forced Ω r 0 z 0 F

theorem zeroSolver (hs : LiftMild.Solver K) : ZeroSolver K := by
  intro a ha F Ω hF
  obtain ⟨z,hz,H⟩ := hs a ha 0 AnnulusBuild.zero_speed 0 F (fun _ _ => MemLp.zero) hF
  refine ⟨z,hz.rest 0 le_rfl,fun r hr => ⟨hz.admissible hr, ?_⟩⟩
  intro φ hφ
  exact H φ ⟨hφ.1,hφ.2.1,(hφ.2.2.1.trans (prod_mono Ioo_subset_Ioi_self (Subset.refl _))),
    hφ.2.2.2⟩

private theorem grad_two (hg : SmoothTest Ω g) : MemLp (grad g) 2 (dx Ω) := by
  refine memLp_pi_iff.mpr fun i => ?_
  have h := Tested.smooth_Dx hg i
  exact (h.1.continuous.memLp_of_hasCompactSupport (μ := volume) h.2.1).restrict Ω

private theorem stationary (hg : SmoothTest Ω g) (hdiv : ∀ y, divV g y = 0) (r : ℝ) :
    Admissible Ω r (fun _ => g) (fun _ => grad g) := by
  have h := Geometry.datum_of_smoothTest hg hdiv
  have hG := grad_two hg
  have ht : ZeroTrace Ω g (grad g) := by
    refine ⟨h.1,hG,fun _ => g,fun _ => hg,?_,?_⟩ <;> simp
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  refine ⟨h.1.aestronglyMeasurable.comp_snd, ?_, hG.comp_snd _,
    ae_of_all _ fun _ => ht, fun _ _ => h.2, fun _ _ => continuousOn_const⟩
  exact (iSup₂_le fun _ _ => le_rfl).trans_lt h.1.eLpNorm_lt_top

private theorem stationary_forced (hg : SmoothTest Ω g) (hr : 0 < r) :
    Forced Ω r 0 (fun _ => g) 0 (fun _ => -grad g) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have he : timeSource (fun _ => g) = 0 := by funext s y; simp [timeSource]
  have hf : flux 0 (fun _ => g) = fun _ => -grad g := by
    funext s y i
    fin_cases i <;> simp [flux,grad]
  have hg' : MemLp g 2 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict Ω
  rw [← he, ← hf]
  exact correction_parts hr (fun _ _ => hg.1) (fun _ => ⟨_, (LipschitzWith.const _).lipschitzOnWith⟩)
    (ae_of_all _ fun _ _ => differentiableAt_const _)
    (hg'.comp_snd _) (by rw [he]; exact MemLp.zero)
    (fun i => (memLp_pi_iff.mp (grad_two hg) i).comp_snd _) 0

/-- A single solution on all finite windows, with an exact initial
value, for a smooth solenoidal datum and an arbitrary locally L² load. -/
theorem stokes_solution (hs : ZeroSolver K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hg : SmoothTest (exterior K a) g) (hdiv : ∀ y, divV g y = 0)
    (hF : ∀ r > 0, MemLp (Function.uncurry F) 2 (cylinder (exterior K a) r)) :
    ∃ u : Flow, u 0 = g ∧ ∀ r > 0,
      (∃ G, Admissible (exterior K a) r u G) ∧ Forced (exterior K a) r 0 u 0 F := by
  let Ω := exterior K a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let D : Stress := fun _ => -grad g
  have hD (r : ℝ) : MemLp (Function.uncurry D) 2 (cylinder Ω r) :=
    (grad_two hg).neg.comp_snd _
  obtain ⟨z,hz,H⟩ := hs a ha (D - F) (fun r hr => (hD r).sub (hF r hr))
  let u := (fun _ : ℝ => g) - z
  refine ⟨u,by simp [u,hz],fun r hr => ?_⟩
  obtain ⟨⟨G,hG⟩,he⟩ := H r hr
  refine ⟨⟨_,(stationary hg hdiv r).sub hG⟩, ?_⟩
  intro φ hφ
  have he₁ : Work Ω (density 0 (fun _ => g) 0 D φ) 0 := stationary_forced hg hr _ hφ
  have he₂ : Work Ω (density 0 z 0 (D-F) φ) 0 := he _ hφ
  have eq : density 0 (fun _ => g) 0 D φ - density 0 z 0 (D-F) φ = density 0 u 0 F φ := by
    funext p
    simp only [density,u,Pi.sub_apply,inner_sub_left,pair,Finset.sum_sub_distrib,
      Pi.zero_apply,inner_zero_left]
    ring
  have hsub := he₁.sub he₂
  rw [eq,sub_zero] at hsub
  exact hsub

end Finn.ReverseFlow
