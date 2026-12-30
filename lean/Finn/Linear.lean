-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Finn.Linear

/-! ## Proposition 7 of the starting problem in the plane

`R a X α Z lam` records the estimates for one admissible solution. Here `α` is the
supremum of the local norms over time. The sequential hypothesis is Lemma 6 after
choosing times that approximate these suprema. -/

variable (R : ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
  (hnonneg : ∀ ⦃a X α Z lam⦄, R a X α Z lam → 0 ≤ X ∧ 0 ≤ α ∧ 0 ≤ Z)
  (hlam : ∀ ⦃a X α Z lam⦄, R a X α Z lam → lam ∈ Icc (0 : ℝ) 1)
  (hscale : ∀ ⦃a X α Z lam⦄, R a X α Z lam → ∀ t : ℝ, 0 < t → t * lam ≤ 1 →
    R a (t * X) (t * α) (t * Z) (t * lam))
  (hfar : ∃ K : ℝ, ∀ ⦃a X α Z lam⦄, R a X α Z lam → X ≤ K * (α + Z))
  (hcompact : ∀ a X α Z lam : ℕ → ℝ, (∀ n, R (a n) (X n) (α n) (Z n) (lam n)) →
    Tendsto a atTop (𝓝[>] 0) → BddAbove (range X) → Tendsto Z atTop (𝓝 0) →
    Tendsto α atTop (𝓝 0))

include hnonneg hfar hcompact in
/-- On each bounded range of `X`, Lemmas 5 and 6 give simultaneous smallness
of `X` for small positive `a` and small data `Z`. -/
theorem uniform_small (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a X α Z lam, 0 < a → a ≤ δ → R a X α Z lam →
      X ≤ M → Z ≤ δ → X ≤ η := by
  by_contra! h
  obtain ⟨d, _, hdpos, hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a X α Z lam hapos ha hR hX hZ hbad using fun n => h (d n) (hdpos n)
  have ha₀ : Tendsto a atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hapos⟩
    exact tendsto_const_nhds.squeeze hd (fun n => (hapos n).le) ha
  have hZ₀ : Tendsto Z atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze hd (fun n => (hnonneg (hR n)).2.2) hZ
  have hbounded : BddAbove (range X) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hX n
  have hα := hcompact a X α Z lam hR ha₀ hbounded hZ₀
  obtain ⟨K, hK⟩ := hfar
  have hlim : Tendsto (fun n => K * (α n + Z n)) atTop (𝓝 0) := by
    simpa using (hα.add hZ₀).const_mul K
  exact hη.not_ge (ge_of_tendsto' hlim fun n => (hbad n).le.trans (hK (hR n)))

include hnonneg hlam hscale hfar hcompact in
/-- Proposition 7. The same cutoff and constant work for the entire family.
The modulus for zero data is nonnegative and nondecreasing. -/
theorem proposition7 :
    ∃ (a₁ C : ℝ) (ε₁ : ℝ → ℝ), 0 < a₁ ∧ 0 < C ∧
      (∀ a, 0 ≤ ε₁ a) ∧ Monotone ε₁ ∧ Tendsto ε₁ (𝓝[>] 0) (𝓝 0) ∧
      ∀ ⦃a X α Z lam⦄, 0 < a → a ≤ a₁ → R a X α Z lam →
        X ≤ C * Z + C * lam ∧ (Z = 0 → X ≤ ε₁ a) := by
  -- A violation of the first estimate would scale to X = 1 with small data.
  obtain ⟨δ, hδ, hsmall⟩ :=
    uniform_small R hnonneg hfar hcompact 1 (show (0 : ℝ) < 1 / 2 by norm_num)
  let a₁ := min δ 1
  let C := a₁⁻¹
  have ha₁ : 0 < a₁ := lt_min hδ zero_lt_one
  have hC : 0 < C := inv_pos.mpr ha₁
  have hbound : ∀ ⦃a X α Z lam⦄, 0 < a → a ≤ a₁ → R a X α Z lam →
      X ≤ C * Z + C * lam := by
    intro a X α Z lam ha ha' hR
    have hZ := (hnonneg hR).2.2
    have hl := (hlam hR).1
    rw [← mul_add]
    by_contra! h
    have hX := lt_of_le_of_lt (mul_nonneg hC.le (add_nonneg hZ hl)) h
    have hscaled : X⁻¹ * Z + X⁻¹ * lam ≤ a₁ := by
      rw [← mul_add, inv_mul_le_iff₀' hX]
      exact ((inv_mul_lt_iff₀ ha₁).mp h).le
    have hZ' : X⁻¹ * Z ≤ δ :=
      (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hX).le hl)).trans
        (hscaled.trans (min_le_left _ _))
    have hl' : X⁻¹ * lam ≤ 1 :=
      (le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr hX).le hZ)).trans
        (hscaled.trans (min_le_right _ _))
    have hR' := hscale hR X⁻¹ (inv_pos.mpr hX) hl'
    rw [inv_mul_cancel₀ hX.ne'] at hR'
    have := hsmall _ _ _ _ _ ha (ha'.trans (min_le_left _ _)) hR' le_rfl hZ'
    norm_num at this
  -- Include zero for empty families and cap the radii at a₁ for a global bound.
  let S (a : ℝ) : Set ℝ :=
    {x | x = 0 ∨ ∃ b α lam, 0 < b ∧ b ≤ a ∧ b ≤ a₁ ∧ R b x α 0 lam}
  have hzero (a : ℝ) : 0 ∈ S a := Or.inl rfl
  have hupper (a : ℝ) : C ∈ upperBounds (S a) := by
    rintro x (rfl | ⟨b, α, lam, hb, _, hb', hR⟩)
    · exact hC.le
    · have hx := hbound hb hb' hR
      rw [mul_zero, zero_add] at hx
      exact hx.trans (mul_le_of_le_one_right hC.le (hlam hR).2)
  have hbdd (a : ℝ) : BddAbove (S a) := ⟨C, hupper a⟩
  let ε₁ (a : ℝ) := sSup (S a)
  have hε (a : ℝ) : 0 ≤ ε₁ a := le_csSup (hbdd a) (hzero a)
  refine ⟨a₁, C, ε₁, ha₁, hC, hε, ?_, ?_, ?_⟩
  · intro a a' haa'
    apply csSup_le_csSup (hbdd a') ⟨0, hzero a⟩
    rintro x (rfl | ⟨b, α, lam, hb, hba, hb', hR⟩)
    · exact hzero a'
    · exact Or.inr ⟨b, α, lam, hb, hba.trans haa', hb', hR⟩
  · refine tendsto_order.mpr ⟨fun y hy => Eventually.of_forall fun a => hy.trans_le (hε a), ?_⟩
    intro y hy
    obtain ⟨r, hr, hsmall'⟩ := uniform_small R hnonneg hfar hcompact C (half_pos hy)
    refine (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mpr ⟨r, hr, fun a ha => ?_⟩
    refine lt_of_le_of_lt (csSup_le ⟨0, hzero a⟩ ?_) (half_lt_self hy)
    intro x hx
    have hxC := hupper a hx
    rcases hx with rfl | ⟨b, α, lam, hb, hba, _, hR⟩
    · exact (half_pos hy).le
    · exact hsmall' _ _ _ _ _ hb (hba.trans ha.2) hR hxC hr.le
  · intro a X α Z lam ha ha' hR
    refine ⟨hbound ha ha' hR, ?_⟩
    rintro rfl
    exact le_csSup (hbdd a) (Or.inr ⟨a, α, lam, ha, le_rfl, ha', hR⟩)

end Finn.Linear
