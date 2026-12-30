-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.GraphProtect

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.GraphApprox


open scoped ContDiff
open Finn.Geometry
variable {B C Ω : Set Plane} {v : Field} {D : Force} {x z : Plane}

/-- Cover induction deletes a core from the required boundary set at
each step. The added compact segments lie in the interior except at
their initial points. -/
theorem cover (hk : IsCompact B) (hpatch : ∀ x ∈ frontier B, ∃ p : Patch B, x ∈ p.core)
    (P : Set Plane → Prop)
    (initial : ∀ C, IsCompact C → C ⊆ interior B → P C)
    (step : ∀ C, IsCompact C → C ⊆ B → ∀ p : Patch B,
      (∀ t ∈ Ioc (0:ℝ) p.δ, P (p.keep C (t • p.d))) → P C) : P B := by
  classical
  have hcov : frontier B ⊆ ⋃ p : Patch B, p.core := fun x hx =>
    mem_iUnion.mpr (hpatch x hx)
  have hfront : IsCompact (frontier B) :=
    hk.of_isClosed_subset isClosed_frontier hk.isClosed.frontier_subset
  obtain ⟨S,hS⟩ := hfront.elim_finite_subcover Patch.core Patch.opened hcov
  suffices ∀ F : Finset (Patch B), ∀ C, IsCompact C → C ⊆ B →
      (∀ y ∈ C, y ∉ interior B → ∃ p ∈ F, y ∈ p.core) → P C by
    refine this S B hk Subset.rfl fun y hy h => ?_
    obtain ⟨p,hp,hcore⟩ := mem_iUnion₂.mp (hS ⟨subset_closure hy,h⟩)
    exact ⟨p,hp,hcore⟩
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro C hc _ h
    refine initial C hc fun y hy => Classical.byContradiction fun he => ?_
    obtain ⟨_,hm,_⟩ := h y hy he
    exact Finset.notMem_empty _ hm
  | @insert p F _ ih =>
    intro C hc hs h
    apply step C hc hs p
    intro t ht
    have hsub := p.keep_subset hs ht
    refine ih _ (p.keep_compact hc _) ?_ ?_
    · exact hsub.trans (union_subset (sdiff_subset.trans hs) interior_subset)
    intro y hy hn
    have hxy := (hsub hy).resolve_right hn
    obtain ⟨q,hq,hc'⟩ := h y hxy.1 hn
    refine ⟨q, (Finset.mem_insert.mp hq).resolve_left ?_, hc'⟩
    rintro rfl
    exact hxy.2 hc'

def Fits (v : Field) (D : Force) (C : Set Plane) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ u : Field, ContDiff ℝ ∞ u ∧
    (∀ y, divV u y = 0) ∧ Disjoint (tsupport u) C ∧
    eLpNorm (u-v) 2 volume < ε ∧ eLpNorm (grad u-D) 2 volume < ε

theorem fits_of_limit {u : ℕ → Field}
    (hs : ∀ n, ContDiff ℝ ∞ (u n) ∧ (∀ y, divV (u n) y = 0) ∧ Disjoint (tsupport (u n)) C)
    (h₁ : Tendsto (fun n => eLpNorm (u n-v) 2 volume) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => eLpNorm (grad (u n)-D) 2 volume) atTop (𝓝 0)) :
    Fits v D C := by
  intro ε hε
  obtain ⟨n,ha,hb⟩ := ((h₁.eventually (gt_mem_nhds hε)).and
    (h₂.eventually (gt_mem_nhds hε))).exists
  exact ⟨u n,(hs n).1,(hs n).2.1,(hs n).2.2,ha,hb⟩

def size (n : ℕ) := (1:ℝ) / (n+1:ℝ)

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

theorem size_lim : Tendsto size atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tends {f : ℕ → ℝ≥0∞} (hf : ∀ n, f n < ENNReal.ofReal (size n)) :
    Tendsto f atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal size_lim
  rw [ENNReal.ofReal_zero] at h
  exact tendsto_const_nhds.squeeze h (fun _ => zero_le) fun n => (hf n).le

end Finn.GraphApprox
