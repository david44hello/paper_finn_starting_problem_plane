-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.GraphApprox


open scoped ContDiff
open Finn.Geometry
variable {B C Ω : Set Plane} {v : Field} {D : Force} {x z : Plane}

/-! Patchwise inward translations. To protect a compact set C on the
body, it suffices to protect the part outside the patch core, the shifted
core, and the short segments along which the cutoff changes. All strictly
positive shifts lie in the interior. -/

structure Patch (B : Set Plane) where
  core : Set Plane
  opened : IsOpen core
  χ : Plane → ℝ
  smooth : SmoothTest univ χ
  one : ∀ y ∈ core, χ y = 1
  d : Plane
  δ : ℝ
  pos : 0 < δ
  enters : ∀ y ∈ tsupport χ ∩ B, ∀ t ∈ Ioc (0:ℝ) δ, y + t • d ∈ interior B

theorem patch {U : Set Plane} {d : Plane} {δ : ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (hδ : 0 < δ) (he : ∀ y ∈ U ∩ B, ∀ t ∈ Ioc (0:ℝ) δ, y + t • d ∈ interior B) :
    ∃ p : Patch B, x ∈ p.core := by
  obtain ⟨L,hL,hxL,hLU⟩ := exists_compact_between (isCompact_singleton (x := x)) ho
    (singleton_subset_iff.mpr hx)
  obtain ⟨M,hM,hxM,hML⟩ := exists_compact_between (isCompact_singleton (x := x))
    isOpen_interior hxL
  obtain ⟨χ,hχ,_,hs,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hM.isClosed hML
  have hsub : tsupport χ ⊆ L := by
    rw [tsupport,hs]
    exact closure_minimal interior_subset hL.isClosed
  refine ⟨⟨interior M,isOpen_interior,χ,
    ⟨hχ,hL.of_isClosed_subset (isClosed_tsupport _) hsub,subset_univ _⟩,
    fun y hy => (h₁ _).mp (interior_subset hy),d,δ,hδ,?_⟩,hxM rfl⟩
  exact fun y hy => he y ⟨hLU (hsub hy.1),hy.2⟩

namespace Patch
variable (p : Patch B)

theorem core_support : p.core ⊆ tsupport p.χ := by
  intro y hy
  exact subset_tsupport _ (show p.χ y ≠ 0 by rw [p.one y hy]; exact one_ne_zero)

def keep (C : Set Plane) (z : Plane) : Set Plane :=
  (C \ p.core) ∪ ((fun y => y+z) '' (C ∩ tsupport p.χ)) ∪
    (fun q : Plane × ℝ => q.1 + q.2 • z) '' (((C \ p.core) ∩ tsupport p.χ) ×ˢ Icc (0:ℝ) 1)

theorem keep_compact (hc : IsCompact C) (z : Plane) : IsCompact (p.keep C z) := by
  have h := hc.diff p.opened
  have h' := isClosed_tsupport p.χ
  exact (h.union ((hc.inter_right h').image (by fun_prop))).union
    ((((h.inter_right h').prod isCompact_Icc)).image (by fun_prop))

theorem keep_subset (hc : C ⊆ B) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) p.δ) :
    p.keep C (t • p.d) ⊆ C \ p.core ∪ interior B := by
  rintro y ((hy | ⟨w,⟨hw,hχ⟩,rfl⟩) | ⟨⟨w,r⟩,⟨⟨hw,hχ⟩,hr⟩,rfl⟩)
  · exact Or.inl hy
  · exact Or.inr (p.enters w ⟨hχ,hc hw⟩ t ht)
  dsimp only at hr hw hχ ⊢
  rcases hr.1.eq_or_lt with e|h
  · rw [← e,zero_smul,add_zero]
    exact Or.inl hw
  rw [smul_smul]
  exact Or.inr (p.enters w ⟨hχ,hc hw.1⟩ _ ⟨mul_pos h ht.1,
    (mul_le_of_le_one_left ht.1.le hr.2).trans ht.2⟩)

end Patch
end Finn.GraphApprox
