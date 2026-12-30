-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields
public import Finn.Strong

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Finn.Vanish

/-! The last step of Lemma 3, for the two adjoint families extended to the plane. -/

/-- Interpolate the spatial norms by applying Hölder with exponents 8/5 and 8
to the factors ‖f‖^(3/4) and ‖f‖^(1/4). -/
theorem interpolate (f : Field) (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (4/3) volume ≤
      eLpNorm f (6/5) volume ^ (3/4 : ℝ) * eLpNorm f 2 volume ^ (1/4 : ℝ) := by
  have : ENNReal.HolderTriple (8/5) 8 (4/3) := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have h₁ : (8/5 : ℝ≥0∞) * ENNReal.ofReal (3/4) = 6/5 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul]
  have h₂ : (8 : ℝ≥0∞) * ENNReal.ofReal (1/4) = 2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul]
  have hmul : (fun y => ‖f y‖ₑ) =
      (fun y => ‖f y‖ₑ ^ (3/4 : ℝ)) * (fun y => ‖f y‖ₑ ^ (1/4 : ℝ)) := by
    funext y
    rw [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  calc
    _ = eLpNorm (fun y => ‖f y‖ₑ) (4/3) volume := (eLpNorm_eNorm f hf).symm
    _ ≤ eLpNorm (fun y => ‖f y‖ₑ ^ (3/4 : ℝ)) (8/5) volume *
        eLpNorm (fun y => ‖f y‖ₑ ^ (1/4 : ℝ)) 8 volume := by
      rw [hmul]
      exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (by norm_num)
    _ = _ := by
      rw [eLpNorm_eNorm_rpow f hf (by norm_num : (0 : ℝ) < 3/4),
        eLpNorm_eNorm_rpow f hf (by norm_num : (0 : ℝ) < 1/4), h₁, h₂]

/-- The spatial Hilbert space of the extended fields. -/
abbrev L2Plane := Lp Vec 2 (volume : Measure Plane)

/-- Strong convergence of both L² representatives to one limit gives convergence
of the field differences in L^(4/3), provided both L^(6/5) norms stay bounded. -/
theorem tendsto_sub {v w : ℕ → Field} {C : ℝ≥0∞} (hC : C < ⊤)
    (hv : ∀ j, eLpNorm (v j) (6/5) volume ≤ C)
    (hw : ∀ j, eLpNorm (w j) (6/5) volume ≤ C)
    {x y : ℕ → L2Plane} {u : L2Plane}
    (hx : ∀ j, ⇑(x j) =ᵐ[volume] v j) (hy : ∀ j, ⇑(y j) =ᵐ[volume] w j)
    (hxlim : Tendsto x atTop (𝓝 u)) (hylim : Tendsto y atTop (𝓝 u)) :
    Tendsto (fun j => eLpNorm (v j - w j) (4/3) volume) atTop (𝓝 0) := by
  have hd := hxlim.edist hylim
  rw [edist_self] at hd
  have hfinite : (C + C) ^ (3/4 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.mpr ⟨hC, hC⟩).ne
  have hlim := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hfinite.ne
    (by norm_num : (0 : ℝ) < 1/4)).comp hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun j => ?_
  have hm : AEStronglyMeasurable (v j - w j) volume :=
    ((Lp.aestronglyMeasurable (x j)).congr (hx j)).sub
      ((Lp.aestronglyMeasurable (y j)).congr (hy j))
  have hp : (1 : ℝ≥0∞) ≤ 6/5 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have hb : eLpNorm (v j - w j) (6/5) volume ≤ C + C :=
    (eLpNorm_sub_le hp).trans (add_le_add (hv j) (hw j))
  rw [Function.comp_apply, Lp.edist_def, eLpNorm_congr_ae ((hx j).sub (hy j))]
  exact (interpolate _ hm).trans
    (mul_le_mul_left (ENNReal.rpow_le_rpow hb (by norm_num)) _)

/-- A sequence of suprema tends to zero if every subsequence, sampled at arbitrary
points, has a further subsequence tending to zero. No supremum need be attained. -/
theorem tendsto_iSup_of_subseq {ι : Type*} (F : ℕ → ι → ℝ≥0∞)
    (h : ∀ n : ℕ → ℕ, StrictMono n → ∀ τ : ℕ → ι,
      ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun j => F (n (s j)) (τ (s j))) atTop (𝓝 0)) :
    Tendsto (fun m => ⨆ t, F m t) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_contra hne
  have hbad : ∃ᶠ m in atTop, ε < ⨆ t, F m t := by
    simpa [Filter.Frequently] using hne
  obtain ⟨n, hn, hn'⟩ := extraction_of_frequently_atTop hbad
  choose τ hτ using fun i => lt_iSup_iff.mp (hn' i)
  obtain ⟨s, _, hs⟩ := h n hn τ
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp hs ε hε).exists
  exact (hτ (s j)).not_ge hj

/-- Compactness input for Lemma 3. Along a common extraction of the indices and
times, the exterior representatives `x` converge weakly to `u` and the free
representatives `x₀` converge strongly to `u` (hence also weakly). The energies
are normalized as in `Finn.energy_strong`, with twice the dissipations `d` and `D`.
The almost-everywhere equalities refer only to the extracted fields. -/
def EnergyCompact (g g₀ : ℕ → ℝ → Field) (k : ℝ) : Prop :=
  ∀ n : ℕ → ℕ, StrictMono n → ∀ τ : ℕ → Icc (0 : ℝ) k,
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ (x x₀ : ℕ → L2Plane) (u : L2Plane) (d : ℕ → ℝ) (D c : ℝ),
        (∀ j, ⇑(x j) =ᵐ[volume] g (n (s j)) (τ (s j))) ∧
        (∀ j, ⇑(x₀ j) =ᵐ[volume] g₀ (n (s j)) (τ (s j))) ∧
        (∀ j, ‖x j‖ ^ 2 + d j = c) ∧
        ‖u‖ ^ 2 + D = c ∧
        (∀ y : L2Plane, Tendsto (fun j => inner ℝ (x j) y) atTop (𝓝 (inner ℝ u y))) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, D - ε ≤ d j) ∧
        Tendsto x₀ atTop (𝓝 u)

/-- Final implication of Lemma 3 for exterior and free adjoint fields on [0,k].
The two uniform L^(6/5) bounds share the finite constant `C`. -/
theorem tendsto_sup {g g₀ : ℕ → ℝ → Field} {k : ℝ} (_hk : 0 < k)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hg : ∀ n, ∀ t ∈ Icc (0 : ℝ) k, eLpNorm (g n t) (6/5) volume ≤ C)
    (hg₀ : ∀ n, ∀ t ∈ Icc (0 : ℝ) k, eLpNorm (g₀ n t) (6/5) volume ≤ C)
    (hc : EnergyCompact g g₀ k) :
    Tendsto (fun n => ⨆ t ∈ Icc (0 : ℝ) k, eLpNorm (g n t - g₀ n t) (4/3) volume)
      atTop (𝓝 0) := by
  simp_rw [← iSup_subtype'']
  refine tendsto_iSup_of_subseq _ fun n hn τ => ?_
  obtain ⟨s, hs, x, x₀, u, d, D, c, hx, hx₀, he, hu, hweak, hlsc, hfree⟩ := hc n hn τ
  have hstrong := energy_strong x u d D c he hu hweak hlsc
  exact ⟨s, hs, tendsto_sub hC
    (fun j => hg (n (s j)) _ (τ (s j)).property)
    (fun j => hg₀ (n (s j)) _ (τ (s j)).property) hx hx₀ hstrong hfree⟩

end Finn.Vanish
