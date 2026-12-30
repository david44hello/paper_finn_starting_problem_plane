-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraSolveSpec
public import Finn.WindowVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraSolve

/-! ## The diagonal Volterra equation in Section 2

Consider the sum of the norms of the first n Neumann terms. A single
convolution estimate gives a finite weighted bound for each n. Since these
partial sums increase, each satisfies the *same* scalar Volterra inequality.
This removes the dependence on n and gives an absolutely summable majorant
also under the time integral, separately at every positive final time.
-/

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : ℝ → ℝ → Y →L[ℝ] Y} {g v w : ℝ → Y} {C k : ℝ}

/-- Evaluation on a varying vector follows from strong operator measurability
by simple approximation and continuity of each individual operator. -/
theorem Action.apply (hA : Action A) (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun p : ℝ × ℝ => A p.1 p.2 (v p.2)) := by
  induction v, hv using StronglyMeasurable.induction with
  | @ind x s hs =>
    convert (hA x).indicator (measurable_snd hs) using 1
    funext p
    by_cases h : p.2 ∈ s <;> simp [h]
  | add _ _ _ _ hf hg =>
    simp only [Pi.add_apply, map_add]
    exact hf.add hg
  | lim _ _ hm ht =>
    refine stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.mpr fun p => ?_)
    exact ((A p.1 p.2).continuous.tendsto _).comp (ht p.2)

theorem Action.slice (hA : Action A) (hv : StronglyMeasurable v) (t : ℝ) :
    StronglyMeasurable (fun u => A t u (v u)) :=
  (hA.apply hv).comp_measurable (measurable_const.prodMk measurable_id)

theorem Action.integral (hA : Action A) (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun t => ∫ u in Ioo 0 t, A t u (v u)) := by
  let S := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  convert ((hA.apply hv).indicator hs).integral_prod_right' (ν := volume) using 1
  funext t
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  by_cases h : u ∈ Ioo 0 t
  · rw [indicator_of_mem h, indicator_of_mem (show (t,u) ∈ S from h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show (t,u) ∉ S from h)]

/-- Successive terms, starting with the prescribed inhomogeneity. -/
def term (A : ℝ → ℝ → Y →L[ℝ] Y) (g : ℝ → Y) : ℕ → ℝ → Y
  | 0 => g
  | n+1 => fun t => ∫ u in Ioo 0 t, A t u (term A g n u)

theorem term_meas (hA : Action A) (hg : StronglyMeasurable g) (n : ℕ) :
    StronglyMeasurable (term A g n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact hA.integral ih

/-- Scalar convolution majorizing the action of the operator kernel. -/
private def conv (C : ℝ) (X : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal C * ∫⁻ u in Ioo 0 t, ENNReal.ofReal ((t-u) ^ (-(1/2:ℝ))) * X u

private theorem action_le (hc : 0 < C) (hK : KernelBound A C)
    {t u : ℝ} (hu : u ∈ Ioo 0 t) (x : Y) :
    ‖A t u x‖ₑ ≤ ENNReal.ofReal C * (ENNReal.ofReal ((t-u) ^ (-(1/2:ℝ))) * ‖x‖ₑ) := by
  have h := sub_pos.mpr hu.2
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hK t u hu x)

private theorem lintegral_le_conv (hc : 0 < C) (hK : KernelBound A C)
    (v : ℝ → Y) (t : ℝ) :
    (∫⁻ u in Ioo 0 t, ‖A t u (v u)‖ₑ) ≤ conv C (fun u => ‖v u‖ₑ) t := by
  rw [conv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact action_le hc hK hu _

private def mass (A : ℝ → ℝ → Y →L[ℝ] Y) (g : ℝ → Y) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range n, ‖term A g j t‖ₑ

private theorem mass_succ (hc : 0 < C) (hK : KernelBound A C)
    (hA : Action A) (hg : StronglyMeasurable g) (n : ℕ) (t : ℝ) :
    mass A g (n+1) t ≤ ‖g t‖ₑ + conv C (mass A g n) t := by
  rw [mass, Finset.sum_range_succ', add_comm, term]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ j ∈ Finset.range n, conv C (fun u => ‖term A g j u‖ₑ) t := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [term]
      exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_le_conv hc hK _ _)
    _ = _ := by
      simp only [conv, mass, ← Finset.mul_sum]
      rw [← lintegral_finsetSum (Finset.range n)
        (f := fun j u => ENNReal.ofReal ((t-u) ^ (-(1/2:ℝ))) * ‖term A g j u‖ₑ)
        (fun j _ => Measurable.mul (by fun_prop) (term_meas hA hg j).eNorm)]
      simp only [Finset.mul_sum]

variable {B : ℝ≥0∞}

private theorem preliminary (hk : 0 < k) (hc : 0 < C) (hb : B < ⊤)
    (hA : Action A) (hK : KernelBound A C) (hg : StronglyMeasurable g)
    (h0 : ∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B)
    (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Ioc 0 k,
      mass A g n t ≤ ENNReal.ofReal (L * t ^ (-(1/2:ℝ))) * B := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ _ => by simp [mass]⟩
  | succ n ih =>
    obtain ⟨L, hl, hi⟩ := ih
    obtain ⟨D, hd, hD⟩ := Window.duhamel_gain hk hc hl
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine ⟨D, hd, fun t ht => (mass_succ hc hK hA hg n t).trans ?_⟩
    exact (add_le_add (h0 t ht.1) le_rfl).trans (hD B hb _ hi t ht)

private theorem weighted {L t : ℝ} (hl : 0 < L) (ht : 0 < t) {x : ℝ≥0∞}
    (hx : x ≤ ENNReal.ofReal (L * t ^ (-(1/2:ℝ))) * B) :
    ENNReal.ofReal (t ^ (1/2:ℝ)) * x ≤ ENNReal.ofReal L * B := by
  refine (mul_le_mul_right hx _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg ht.le]
  have := Real.rpow_pos_of_pos ht (1/2:ℝ)
  congr 2
  field_simp

/-- A uniform bound on the full absolute series, linear in the size of the
datum. Its coefficient is independent of the operators and of the datum. -/
theorem absolute_bound (hk : 0 < k) (hc : 0 < C) :
    ∃ L : ℝ, 0 < L ∧ ∀ (A : ℝ → ℝ → Y →L[ℝ] Y) (g : ℝ → Y) (B : ℝ≥0∞), B < ⊤ →
      Action A → KernelBound A C → StronglyMeasurable g →
      (∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B) →
      ∀ t ∈ Ioc 0 k, (∑' n, ‖term A g n t‖ₑ) ≤
        ENNReal.ofReal (L * t ^ (-(1/2:ℝ))) * B := by
  obtain ⟨L, hl, hL⟩ := Window.volterra hk hc
  refine ⟨L, hl, fun A g B hb hA hK hg h0 t ht => ENNReal.tsum_le_of_sum_range_le fun n => ?_⟩
  obtain ⟨D, hd, hD⟩ := preliminary hk hc hb hA hK hg h0 n
  refine hL B hb (mass A g n) ⟨ENNReal.ofReal D * B,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb, fun u hu => weighted hd hu.1 (hD u hu)⟩
    (fun u hu => ?_) t ht
  have hmono : mass A g n u ≤ mass A g (n+1) u := by
    rw [mass, mass, Finset.sum_range_succ]
    exact le_self_add
  exact hmono.trans ((mass_succ hc hK hA hg n u).trans (add_le_add (h0 u hu.1) le_rfl))

private theorem conv_finite (hc : 0 < C) (hb : B < ⊤)
    (hA : Action A) (hK : KernelBound A C) (hg : StronglyMeasurable g)
    (h0 : ∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B)
    {t : ℝ} (ht : 0 < t) :
    conv C (fun u => ∑' n, ‖term A g n u‖ₑ) t < ⊤ := by
  obtain ⟨L, hl, hL⟩ := absolute_bound (Y := Y) ht hc
  obtain ⟨D, _, hD⟩ := Window.duhamel_gain ht hc hl
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h := hD B hb _ (hL A g B hb hA hK hg h0) t ⟨ht, le_rfl⟩
  exact lt_of_le_of_lt (le_add_self.trans h) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)

/-- Absolute integrability of the series of integrands at a fixed final time.
In particular, every individual iteration uses an integrable function. -/
theorem integral_series_lt_top (hc : 0 < C) (hb : B < ⊤)
    (hA : Action A) (hK : KernelBound A C) (hg : StronglyMeasurable g)
    (h0 : ∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B)
    {t : ℝ} (ht : 0 < t) :
    (∑' n, ∫⁻ u in Ioo 0 t, ‖A t u (term A g n u)‖ₑ) < ⊤ := by
  refine lt_of_le_of_lt ?_ (conv_finite hc hb hA hK hg h0 ht)
  rw [← lintegral_tsum (f := fun n u => ‖A t u (term A g n u)‖ₑ)
    (fun n => (hA.slice (term_meas hA hg n) t).eNorm.aemeasurable),
    conv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => action_le hc hK hu _

theorem term_integrable (hc : 0 < C) (hb : B < ⊤)
    (hA : Action A) (hK : KernelBound A C) (hg : StronglyMeasurable g)
    (h0 : ∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => A t u (term A g n u)) (Ioo 0 t) :=
  ⟨(hA.slice (term_meas hA hg n) t).aestronglyMeasurable,
    lt_of_le_of_lt (le_tsum (fun j => ∫⁻ u in Ioo 0 t, ‖A t u (term A g j u)‖ₑ) n)
      (integral_series_lt_top hc hb hA hK hg h0 ht)⟩

/-- The Neumann series for the differentiated flow. -/
def series (A : ℝ → ℝ → Y →L[ℝ] Y) (g : ℝ → Y) (t : ℝ) : Y :=
  ∑' n, term A g n t

section Complete

variable [CompleteSpace Y]

theorem term_summable (hc : 0 < C) (hb : B < ⊤)
    (hA : Action A) (hK : KernelBound A C) (hg : StronglyMeasurable g)
    (h0 : ∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B)
    {t : ℝ} (ht : 0 < t) : Summable (fun n => term A g n t) := by
  obtain ⟨L, _, hL⟩ := absolute_bound (Y := Y) ht hc
  have h := hL A g B hb hA hK hg h0 t ⟨ht, le_rfl⟩
  exact Summable.of_norm (tsum_eNorm_ne_top_iff_summable_norm.mp
    (lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)).ne)

theorem series_eqn (hc : 0 < C) (hb : B < ⊤)
    (hA : Action A) (hK : KernelBound A C) (hg : StronglyMeasurable g)
    (h0 : ∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B)
    {t : ℝ} (ht : 0 < t) :
    series A g t = g t + ∫ u in Ioo 0 t, A t u (series A g u) := by
  unfold series
  rw [(term_summable hc hb hA hK hg h0 ht).tsum_eq_zero_add]
  congr 1
  have hi := integral_series_lt_top hc hb hA hK hg h0 ht
  simp only [term]
  rw [← integral_tsum (f := fun n u => A t u (term A g n u))
    (fun n => (hA.slice (term_meas hA hg n) t).aestronglyMeasurable) hi.ne]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  exact ((A t u).map_tsum (term_summable hc hb hA hK hg h0 hu.1)).symm

/-- The globally defined Neumann series solves the equation, with an
arbitrary finite size factor B for the free datum. -/
theorem series_solution (hc : 0 < C) (hb : B < ⊤)
    (hA : Action A) (hK : KernelBound A C) (hg : StronglyMeasurable g)
    (h0 : ∀ t : ℝ, 0 < t → ‖g t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B) :
    Solution A g (series A g) := by
  have hm : StronglyMeasurable (series A g) := StronglyMeasurable.tsum (term_meas hA hg)
  refine ⟨hm, ?_, ?_, fun _ ht => series_eqn hc hb hA hK hg h0 ht⟩
  · intro k hk
    obtain ⟨L, hl, hL⟩ := absolute_bound (Y := Y) hk hc
    have hf : ENNReal.ofReal L * B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb
    refine ⟨(ENNReal.ofReal L * B).toReal + 1, by positivity, fun t ht => ?_⟩
    have h : ‖series A g t‖ₑ ≤ ENNReal.ofReal (L * t ^ (-(1/2:ℝ))) * B :=
      eNorm_tsum_le_tsum_eNorm.trans (hL A g B hb hA hK hg h0 t ht)
    have h' := ENNReal.toReal_mono hf.ne (weighted hl ht.1 h)
    have ht' := ht.1
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h'
    exact h'.trans (le_add_of_nonneg_right zero_le_one)
  · intro t ht
    refine ⟨(hA.slice hm t).aestronglyMeasurable,
      lt_of_le_of_lt (lintegral_le_conv hc hK _ _) ?_⟩
    refine lt_of_le_of_lt ?_ (conv_finite hc hb hA hK hg h0 ht)
    exact mul_le_mul_right (lintegral_mono fun _ =>
      mul_le_mul_right eNorm_tsum_le_tsum_eNorm _) _

end Complete

/-- Uniqueness on positive times. The homogeneous difference inequality
has zero initial term, so the preliminary weighted bounds suffice. -/
theorem Solution.unique (hv : Solution A g v) (hw : Solution A g w)
    (hc : 0 < C) (hK : KernelBound A C) : EqOn v w (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  obtain ⟨M, _, hm⟩ := hv.bound t ht'
  obtain ⟨N, _, hn⟩ := hw.bound t ht'
  obtain ⟨L, _, hL⟩ := Window.volterra ht' hc
  have hbound (u : ℝ) (hu : u ∈ Ioc 0 t) :
      ENNReal.ofReal (u ^ (1/2:ℝ)) * ‖v u - w u‖ₑ ≤ ENNReal.ofReal (M + N) := by
    have hu' := hu.1
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hm _ hu) (hn _ hu)
  have heq (u : ℝ) (hu : u ∈ Ioc 0 t) :
      ‖v u - w u‖ₑ ≤ ENNReal.ofReal (C * u ^ (-(1/2:ℝ))) * 0 +
        conv C (fun r => ‖v r - w r‖ₑ) u := by
    rw [mul_zero, zero_add, hv.eqn u hu.1, hw.eqn u hu.1, add_sub_add_left_eq_sub,
      ← integral_sub (hv.integrable u hu.1) (hw.integrable u hu.1)]
    simp_rw [← map_sub]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_le_conv hc hK (fun r => v r - w r) u)
  have h := hL 0 ENNReal.zero_lt_top (fun u => ‖v u - w u‖ₑ)
    ⟨_, ENNReal.ofReal_lt_top, hbound⟩ heq t ⟨ht', le_rfl⟩
  simpa [sub_eq_zero] using h

/-- Existence and uniqueness for the diagonal equation of Section 2. -/
theorem solve (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    Target Y := by
  intro A g C G hc hG hA hK hg hgb
  have hC : 0 < C + 1 := by positivity
  have hK' : KernelBound A (C + 1) := by
    intro t u hu x
    have h := sub_pos.mpr hu.2
    exact (hK t u hu x).trans (by gcongr; linarith)
  have h0 (t : ℝ) (ht : 0 < t) :
      ‖g t‖ₑ ≤ ENNReal.ofReal ((C + 1) * t ^ (-(1/2:ℝ))) * ENNReal.ofReal G := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (hgb t ht).trans ?_
    rw [mul_comm G, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hv := series_solution hC ENNReal.ofReal_lt_top hA hK' hg h0
  exact ⟨_, hv, fun _ hw => hv.unique hw hc hK⟩

end Finn.VolterraSolve
