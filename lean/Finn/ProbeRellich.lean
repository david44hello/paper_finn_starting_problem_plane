-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.AnnulusMeans

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ProbeRellich

open Metric Annulus

/-! Local L² compactness for pairing with weakly null tests. We translate on
a compact set inside the region of differentiability, and use finitely many
ball means to approximate the restricted fields. -/

variable {S W : Set Plane} {v : Field} {M : ℝ≥0∞} {z : Plane} {δ : ℝ}

private theorem direction_two (hd : ∀ i, eLpNorm (Dx i v) 2 (dx W) ≤ M) (z : Plane) :
    eLpNorm (direction z v) 2 (dx W) ≤ 2 * M * ‖z‖ₑ := by
  have he : direction z v = z.1 • Dx 0 v + z.2 • Dx 1 v := by
    have hz : z = z.1 • axis 0 + z.2 • axis 1 := by ext <;> simp [axis]
    funext x
    change fderiv ℝ v x z = z.1 • fderiv ℝ v x (axis 0) + z.2 • fderiv ℝ v x (axis 1)
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
  have h₁ : ‖z.1‖ₑ ≤ ‖z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have h₂ : ‖z.2‖ₑ ≤ ‖z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  rw [he]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul]
  exact (add_le_add (mul_le_mul' h₁ (hd 0)) (mul_le_mul' h₂ (hd 1))).trans_eq (by ring)

private theorem line_integral (ho : IsOpen W) (hc : ContDiffOn ℝ 1 v W)
    {x : Plane} (hs : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ W) :
    diff v z x = ∫ t in Ioc (0 : ℝ) 1, direction z v (x + t • z) := by
  let γ (t : ℝ) := x + t • z
  have hγ : Continuous γ := by unfold γ; fun_prop
  have hD : ContinuousOn (direction z v) W :=
    (hc.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  have hseg : MapsTo γ (uIcc 0 1) W := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => hs t ht
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (v ∘ γ) (direction z v (γ t)) t := by
    have h : HasDerivAt γ z t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const z).const_add x
    exact ((hc.differentiableOn one_ne_zero _ (hseg ht)).differentiableAt
      (ho.mem_nhds (hseg ht))).hasFDerivAt.comp_hasDerivAt t h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hD.comp hγ.continuousOn hseg).intervalIntegrable)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  simpa [diff, γ] using he.symm

/-- Translation on S uses only the L² bounds for the partial derivatives on W. -/
theorem translate_one (ho : IsOpen W) (hS : MeasurableSet S)
    (hδ : cthickening δ S ⊆ W) (hz : ‖z‖ ≤ δ)
    (hc : ContDiffOn ℝ 1 v W) (hd : ∀ i, eLpNorm (Dx i v) 2 (dx W) ≤ M) :
    (∫⁻ x in S, ‖diff v z x‖ₑ) ≤ 2 * M * ‖z‖ₑ * volume S ^ (1/2 : ℝ) := by
  have hs (x : Plane) (hx : x ∈ S) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      x + t • z ∈ W := by
    apply hδ
    apply mem_cthickening_of_dist_le _ x δ S hx
    rw [dist_comm, dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  have hm : Measurable (direction z v) := measurable_fderiv_apply_const ℝ v z
  have hp : Measurable (Function.uncurry fun (x : Plane) (t : ℝ) =>
      ‖direction z v (x + t • z)‖ₑ) :=
    (hm.comp (show Measurable (fun p : Plane × ℝ => p.1 + p.2 • z) by fun_prop)).eNorm
  calc
    _ ≤ ∫⁻ x in S, ∫⁻ t in Ioc (0 : ℝ) 1, ‖direction z v (x + t • z)‖ₑ := by
      refine setLIntegral_mono' hS fun x hx => ?_
      rw [line_integral ho hc (hs x hx)]
      exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in S, ‖direction z v (x + t • z)‖ₑ :=
      lintegral_lintegral_swap hp.aemeasurable
    _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, 2 * M * ‖z‖ₑ * volume S ^ (1/2 : ℝ) := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      let f : Field := fun x => direction z v (x + t • z)
      have hf : Measurable f := hm.comp (measurable_id.add_const _)
      have ht' : S ⊆ (fun x => x + t • z) ⁻¹' W :=
        fun x hx => hs x hx t ⟨ht.1.le, ht.2⟩
      have h₂ : eLpNorm f 2 (dx S) ≤ 2 * M * ‖z‖ₑ := by
        refine (eLpNorm_mono_measure f (Measure.restrict_mono_set volume ht')).trans ?_
        exact (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
          ((measurePreserving_add_right volume (t • z)).restrict_preimage
            ho.measurableSet)).trans_le (direction_two hd z)
      have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
        (μ := dx S) (f := f) (by norm_num : (1 : ℝ≥0∞) ≤ 2) one_pos
      rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable] at h₁
      norm_num [dx, Measure.restrict_apply_univ] at h₁ ⊢
      exact h₁.trans (mul_le_mul_left h₂ _)
    _ = _ := by simp [Real.volume_Ioc]

/-- Hölder with exponents 3 and 6 on the one-third and two-thirds powers. -/
theorem interpolate_two {μ : Measure Plane} (hv : AEStronglyMeasurable v μ) :
    eLpNorm v 2 μ ≤ eLpNorm v 1 μ ^ (1/3 : ℝ) * eLpNorm v 4 μ ^ (2/3 : ℝ) := by
  have : ENNReal.HolderTriple 3 6 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have h₁ : (3 : ℝ≥0∞) * ENNReal.ofReal (1/3) = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul]
  have h₂ : (6 : ℝ≥0∞) * ENNReal.ofReal (2/3) = 4 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul]
  have he : (fun y => ‖v y‖ₑ) =
      (fun y => ‖v y‖ₑ ^ (1/3 : ℝ)) * (fun y => ‖v y‖ₑ ^ (2/3 : ℝ)) := by
    funext y
    rw [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  calc
    _ = eLpNorm (fun y => ‖v y‖ₑ) 2 μ := (eLpNorm_eNorm v hv).symm
    _ ≤ eLpNorm (fun y => ‖v y‖ₑ ^ (1/3 : ℝ)) 3 μ *
        eLpNorm (fun y => ‖v y‖ₑ ^ (2/3 : ℝ)) 6 μ := by
      rw [he]
      exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (by norm_num)
    _ = _ := by
      rw [eLpNorm_eNorm_rpow v hv (by norm_num : (0 : ℝ) < 1/3),
        eLpNorm_eNorm_rpow v hv (by norm_num : (0 : ℝ) < 2/3), h₁, h₂]

/-- Common bounds for the family. The derivative estimates are local. -/
structure Bounds (W : Set Plane) (M : ℝ≥0∞) (v : Field) : Prop where
  mem : MemLp v 4 volume
  four : eLpNorm v 4 volume ≤ M
  smooth : ContDiffOn ℝ 1 v W
  deriv : ∀ i, eLpNorm (Dx i v) 2 (dx W) ≤ M

private theorem difference_one {w : Field} {r : ℝ}
    (ho : IsOpen W) (hS : MeasurableSet S) (hδ : cthickening δ S ⊆ W)
    (hv : Bounds W M v) (hw : Bounds W M w) (hr : 2*r ≤ δ)
    (z : Plane) (hz : z ∈ ball (0 : Plane) (2*r)) :
    (∫⁻ x in S, ‖diff (v-w) z x‖ₑ) ≤
      8 * M * volume S ^ (1/2 : ℝ) * ENNReal.ofReal r := by
  have hz' : ‖z‖ ≤ 2*r := le_of_lt (by simpa [mem_ball] using hz)
  have ht : ‖z‖ₑ ≤ 2 * ENNReal.ofReal r := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hz').trans_eq (by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat])
  have h₁ := translate_one ho hS hδ (hz'.trans hr) hv.smooth hv.deriv
  have h₂ := translate_one ho hS hδ (hz'.trans hr) hw.smooth hw.deriv
  calc
    _ ≤ ∫⁻ x in S, ‖diff v z x‖ₑ + ‖diff w z x‖ₑ := by
      refine lintegral_mono fun x => ?_
      have he : diff (v-w) z x = diff v z x - diff w z x := by
        simp only [diff, Pi.sub_apply]
        abel
      rw [he]
      exact eNorm_sub_le
    _ ≤ _ := by
      rw [lintegral_add_left' ((diff_mem hv.mem z).restrict S).aestronglyMeasurable.eNorm]
      refine (add_le_add h₁ h₂).trans ?_
      grw [ht]
      exact le_of_eq (by ring)

private theorem choose_scale (hS : volume S < ⊤) (hm : M < ⊤) (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ 2*r ≤ δ ∧
      (ENNReal.ofReal r * volume S +
        4 * (8 * M * volume S ^ (1/2 : ℝ) * ENNReal.ofReal r)) ^ (1/3 : ℝ) *
        (M+M) ^ (2/3 : ℝ) < ENNReal.ofReal ε := by
  have hp : volume S ^ (1/2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hS.ne
  have hc : 8 * M * volume S ^ (1/2 : ℝ) < ⊤ := by finiteness
  have hfour : (M+M) ^ (2/3 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr ⟨hm.ne, hm.ne⟩)
  have h₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ENNReal.tendsto_ofReal h₀
  have hl := (ENNReal.Tendsto.mul_const h (Or.inr hS.ne)).add
    (ENNReal.Tendsto.const_mul (a := 4)
      (ENNReal.Tendsto.const_mul h (Or.inr hc.ne)) (Or.inr (by finiteness)))
  simp only [ENNReal.ofReal_zero, zero_mul, mul_zero, add_zero] at hl
  have ht := ENNReal.Tendsto.mul_const (hl.ennrpow_const (1/3 : ℝ)) (Or.inr hfour.ne)
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at ht
  obtain ⟨r,hr,hr',hsmall⟩ := (eventually_mem_nhdsWithin.and
    ((h₀.eventually (gt_mem_nhds (half_pos hδ))).and
      (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))))).exists
  exact ⟨r,hr,by linarith,hsmall⟩

/-- Finite L² nets on a compact subset, with centers chosen from the family. -/
theorem finite_l2 {α : Type} {u : α → Field} (ho : IsOpen W) (hk : IsCompact S)
    (hs : S ⊆ W) (hm : M < ⊤) (hu : ∀ a, Bounds W M (u a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Set α, T.Finite ∧ ∀ a, ∃ b ∈ T, eLpNorm (u a - u b) 2 (dx S) < ENNReal.ofReal ε := by
  classical
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_cthickening_subset_open ho hs
  obtain ⟨r,hr,hrδ,hscale⟩ := choose_scale hk.measure_lt_top hm hδ hε
  obtain ⟨Y,_,hf,hY⟩ := finite_cover_balls_of_compact hk hr
  obtain ⟨β,hβ,F,hF⟩ := mean_codes u (fun a => (hu a).mem) hm (fun a => (hu a).four) hf hr
  choose rep hrep using fun y : range F => y.property
  refine ⟨range rep, finite_range rep, fun a => ?_⟩
  let y : range F := ⟨F a, a, rfl⟩
  let b := rep y
  refine ⟨b, ⟨y, rfl⟩, ?_⟩
  have hmem := (hu a).mem.sub (hu b).mem
  have h₁ := finite_means hmem hk.measurableSet hr hY (hF a b (hrep y).symm)
    (difference_one ho hk.measurableSet hsub (hu a) (hu b) hrδ)
  have h₄ : eLpNorm (u a - u b) 4 (dx S) ≤ M+M :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_sub_le (by norm_num)).trans (add_le_add (hu a).four (hu b).four))
  exact (interpolate_two (hmem.restrict S).aestronglyMeasurable).trans_lt
    ((mul_le_mul' (ENNReal.rpow_le_rpow h₁ (by norm_num))
      (ENNReal.rpow_le_rpow h₄ (by norm_num))).trans_lt hscale)

/-- The moving pairings vanish when the tests are weakly null in L²
and the fields have uniform local derivative bounds on a neighborhood
of the test supports. -/
theorem pair_vanish {V W : Set Plane} (ho : IsOpen W) (hk : IsCompact (closure V))
    (hs : closure V ⊆ W) {g v : ℕ → Field} {B M : ℝ≥0∞} (hb : B < ⊤) (hm : M < ⊤)
    (hg : ∀ n, SmoothTest V (g n) ∧ eLpNorm (g n) 2 volume ≤ B)
    (hz : ∀ f : Field, MemLp f 2 volume → Tendsto (fun n => Weak.dot f (g n)) atTop (𝓝 0))
    (hv : ∀ᶠ n in atTop, MemLp (v n) 4 volume ∧ eLpNorm (v n) 4 volume ≤ M ∧
      ContDiffOn ℝ 1 (v n) W ∧ ∀ i, eLpNorm (Dx i (v n)) 2 (dx W) ≤ M) :
    Tendsto (fun n => Weak.dot (v n) (g n)) atTop (𝓝 0) := by
  let S := closure V
  have hS : MeasurableSet S := hk.measurableSet
  let : IsFiniteMeasure (volume.restrict S) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top
  have he : ∀ᶠ n in atTop, Bounds W M (v n) := by
    filter_upwards [hv] with n hn
    exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2⟩
  let α := {n : ℕ // Bounds W M (v n)}
  let u : α → Field := fun a => v a.val
  let f : α → Field := fun a => S.indicator (u a)
  have hf (a : α) : MemLp (f a) 2 volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr
      ((a.property.mem.restrict S).mono_exponent (by norm_num))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/2 / (B.toReal + 1)
  have hη : 0 < η := by unfold η; positivity
  have hηB : η * B.toReal ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨T,hT,hnet⟩ := finite_l2 (u := u) ho hk hs hm (fun a => a.property) hη
  have hsmall : ∀ᶠ n in atTop, ∀ b ∈ T, dist (Weak.dot (f b) (g n)) 0 < ε/2 :=
    (eventually_all_finite hT).mpr fun b _ =>
      (Metric.tendsto_nhds.mp (hz _ (hf b))) _ (half_pos hε)
  filter_upwards [he, hsmall] with n hn hsmall'
  let a : α := ⟨n, hn⟩
  obtain ⟨b,hbT,hab⟩ := hnet a
  have hloc : Weak.dot (f a) (g n) = Weak.dot (v n) (g n) :=
    (Tested.dot_indicator_left hS (v n) (g n)).trans
      (Tested.pairing_eq_dot hS ((hg n).1.2.2.trans subset_closure) _)
  have hdiff : (eLpNorm (f a - f b) 2 volume).toReal ≤ η := by
    unfold f
    rw [← indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hab.le).trans_eq (ENNReal.toReal_ofReal hη.le)
  have hg₂ : MemLp (g n) 2 volume :=
    (hg n).1.1.continuous.memLp_of_hasCompactSupport (hg n).1.2.1
  have herr : dist (Weak.dot (f a) (g n)) (Weak.dot (f b) (g n)) ≤ ε/2 := by
    rw [dist_eq_norm, ← Tested.dot_sub_left (Tested.integrable_inner (hf a) hg₂)
      (Tested.integrable_inner (hf b) hg₂)]
    exact (Tested.norm_dot_le ((hf a).sub (hf b)) hg₂).trans
      ((mul_le_mul hdiff (ENNReal.toReal_mono hb.ne (hg n).2) ENNReal.toReal_nonneg hη.le).trans hηB)
  rw [← hloc]
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt herr (hsmall' b hbT)).trans_eq (add_halves ε))

end Finn.ProbeRellich
