-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneLinearIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneLinear
open FarSource Finn.Representation WholeLinear

/-! Finite-delay velocity in the whole plane. All seven integrals have
the same order of integration and the same open interval as in Formula. -/

def first (h : Speed) (c : Coefficients) (t : ℝ) (i : Fin 2) (y : Plane) (τ : ℝ) (z : Plane) :=
  c.first i (t-τ) z • Oseen.first i τ (shift h t y τ z)

def second (h : Speed) (c : Coefficients) (t : ℝ) (i j : Fin 2) (y : Plane) (τ : ℝ) (z : Plane) :=
  c.second i j (t-τ) z • Oseen.second i j τ (shift h t y τ z)

def divergence (h : Speed) (c : Coefficients) (t : ℝ) (y : Plane) (τ : ℝ) (z : Plane) :=
  Oseen.divergence τ (shift h t y τ z) (c.force (t-τ) z)

def gaussian (h : Speed) (w : Flow) (t r : ℝ) (y z : Plane) :=
  Adjoint.heatDensity r (y - (distance h t r, 0) - z) • w (t-r) z

def rhs (h : Speed) (w : Flow) (c : Coefficients) (t r : ℝ) : Field :=
  propagated h w t r + (∑ i, total r (first h c t i)) +
    (∑ i, ∑ j, total r (second h c t i j)) + total r (divergence h c t)

variable {I : Set ℝ} {h : Speed} {w : Flow} {c : Coefficients} {t r : ℝ}

theorem past_mem (hd : Data I h w c) (ht : t ∈ I) {s : ℝ} (hs : s ≤ t) : s ∈ I := by
  rcases hd.interval with hu | ⟨b,hb⟩
  · rw [hu]; exact mem_univ _
  rw [hb] at ht ⊢
  exact lt_of_le_of_lt hs ht

private theorem reflect (hd : Data I h w c) (ht : t ∈ I) (r : ℝ) :
    QuasiMeasurePreserving (fun τ => t-τ) (delays r) (volume.restrict I) :=
  (volume.measurePreserving_sub_left t).quasiMeasurePreserving.restrict
    (fun _ hτ => past_mem hd ht (sub_le_self _ hτ.1.le))

private theorem delayed {E : Type} [TopologicalSpace E] {f : ℝ → Plane → E}
    (hd : Data I h w c) (ht : t ∈ I) (r : ℝ) (hf : Joint I f) :
    AEStronglyMeasurable (fun p : ℝ × Plane => f (t-p.1) p.2) ((delays r).prod volume) :=
  hf.comp_quasiMeasurePreserving ((reflect hd ht r).prodMap (QuasiMeasurePreserving.id volume))

private theorem shifted (hd : Data I h w c) (t : ℝ) :
    Measurable (fun q : Plane × ℝ × Plane => (q.2.1, shift h t q.1 q.2.1 q.2.2)) := by
  have hm : Measurable (ShiftDrift.primitive h) :=
    (intervalIntegral.continuous_primitive hd.speed.1.intervalIntegrable 0).measurable
  have hd' : Measurable (distance h t) := by
    unfold distance
    simp_rw [← ShiftDrift.primitive_sub hd.speed.1.measurable hd.speed.2]
    exact measurable_const.sub (hm.comp (measurable_const.sub measurable_id))
  exact measurable_snd.fst.prodMk ((measurable_fst.sub measurable_snd.snd).sub
    ((hd'.comp measurable_snd.fst).prodMk measurable_const))

private theorem four_dom {F : Plane → Field} {E : Type} [NormedAddCommGroup E] {f : Plane → E}
    (hm : AEStronglyMeasurable f volume) {n : ℕ} {τ d : ℝ}
    (hb : ∀ y z, ‖F y z‖ₑ ≤ 2816 * (K n τ d (y-z) * ‖f z‖ₑ)) :
    four (fun y => ∫⁻ z, ‖F y z‖ₑ) ≤
      2816 * four (fun y => ∫⁻ z, K n τ d (y-z) * ‖f z‖ₑ) := by
  have hk := measurable_K n τ d
  have hh : AEMeasurable (fun p : Plane × Plane => K n τ d (p.1-p.2) * ‖f p.2‖ₑ)
      (volume.prod volume) :=
    (hk.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul hm.eNorm.comp_snd
  refine le_trans (four_mono ?_) (four_const_mul _ hh.lintegral_prod_right').le
  refine ae_of_all _ fun y => ?_
  change _ ≤ 2816 * (∫⁻ z, K n τ d (y-z) * ‖f z‖ₑ)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_mono (hb y)

private theorem delay_three {F : Plane → ℝ → Field} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → Plane → E} {M : ℝ≥0∞} (hr : 0 < r)
    (hM : M < ⊤) (hf : ∀ᵐ τ ∂delays r, eLpNorm (f τ) 3 volume ≤ M)
    (hm : AEStronglyMeasurable (fun q : Plane × ℝ × Plane => F q.1 q.2.1 q.2.2)
      (volume.prod ((delays r).prod volume)))
    (d : ℝ → ℝ) (hb : ∀ τ, 0 < τ → ∀ y z,
      ‖F y τ z‖ₑ ≤ 2816 * (K 3 τ (d τ) (y-z) * ‖f τ z‖ₑ)) : Delay r F := by
  refine Delay.of_power hr (A := 2816 * (8 * 16 ^ 3 : ℝ≥0∞) ^ (1/4 : ℝ) * M)
    (by finiteness) (by norm_num : (-1 : ℝ) < -7/12) hm ?_
  filter_upwards [hf, ae_restrict_mem measurableSet_Ioo] with τ hτ ht
  have hu : MemLp (f τ) 3 volume :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hτ.trans_lt hM)
  refine (four_dom hu.aestronglyMeasurable (hb τ ht.1)).trans (mul_le_mul_right
    ((four_three hu.aestronglyMeasurable ht.1 (d τ)).trans (mul_le_mul_right hτ _)) _ |>.trans_eq ?_)
  ring

theorem first_delay (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r) (i : Fin 2) :
    Delay r (first h c t i) := by
  obtain ⟨M,hM,hf,_⟩ := hd.coefficients t ht
  have hm := delayed hd ht r (hd.fields.first i)
  have hk := (Oseen.measurable_first i).comp (shifted hd t)
  have hfac := factor_lt (p := 1) (r := 3) le_rfl (by norm_num) (by norm_num)
  refine Delay.of_power hr (A := 2816 * (factor 1 3 * M) * 16 ^ (1/4 : ℝ))
    (by finiteness) (by norm_num : (-1 : ℝ) < -3/4)
    (hm.comp_snd.smul hk.aestronglyMeasurable) ?_
  have hp : QuasiMeasurePreserving (fun τ => t-τ) (delays r) (volume.restrict (Iic t)) :=
    (volume.measurePreserving_sub_left t).quasiMeasurePreserving.restrict
      (fun _ hτ => sub_le_self _ hτ.1.le)
  filter_upwards [hp.ae hf, ae_restrict_mem measurableSet_Ioo] with τ hfτ hτ
  have hu := (hfτ i).mem.aestronglyMeasurable
  let d := distance h t τ
  have hb (y z : Plane) : ‖first h c t i y τ z‖ₑ ≤
      2816 * (K 2 τ d (y-z) * ‖c.first i (t-τ) z‖ₑ) := by
    rw [first, eNorm_smul, mul_comm, ← mul_assoc]
    exact mul_le_mul_left (Oseen.bounds.first i τ hτ.1 (shift h t y τ z)) _
  refine (four_dom hu hb).trans ?_
  have hy := four_young_one hu.eNorm (measurable_K 2 τ d)
  simp_rw [mul_comm (‖c.first i (t-τ) _‖ₑ)] at hy
  refine (mul_le_mul_right (hy.trans (mul_le_mul' ((hfτ i).mass (by norm_num))
    (four_two hτ.1 d))) _).trans_eq ?_
  ring

theorem second_delay (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r) (i j : Fin 2) :
    Delay r (second h c t i j) := by
  obtain ⟨M,hM,_,hf⟩ := hd.coefficients t ht
  have hm := delayed hd ht r (hd.fields.second i j)
  have hk := (Oseen.measurable_second i j).comp (shifted hd t)
  refine delay_three (f := fun τ => c.second i j (t-τ)) hr hM ?_
    (hm.comp_snd.smul hk.aestronglyMeasurable) (distance h t) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact (hf _ (sub_le_self _ hτ.1.le) i j).le
  intro τ hτ y z
  rw [second, eNorm_smul, mul_comm, ← mul_assoc]
  exact mul_le_mul_left (Oseen.bounds.second i j τ hτ (shift h t y τ z)) _

theorem divergence_delay (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r) :
    Delay r (divergence h c t) := by
  obtain ⟨M,hM,hf⟩ := hd.force
  have hm := delayed hd ht r hd.fields.force
  have hk := Oseen.measurable_divergence.comp (shifted hd t)
  have hc : Continuous (fun q : (Tensor →L[ℝ] Vec) × Tensor => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  refine delay_three (f := fun τ => c.force (t-τ)) hr hM ((reflect hd ht r).ae hf)
    (hc.comp_aestronglyMeasurable (hk.aestronglyMeasurable.prodMk hm.comp_snd))
    (distance h t) ?_
  intro τ hτ y z
  let T := Oseen.divergence τ (shift h t y τ z)
  have ho : ‖T‖ₑ ≤ 2816 * K 3 τ (distance h t τ) (y-z) := by
    have he := ENNReal.ofReal_le_ofReal (Oseen.divergence_opNorm_le hτ (shift h t y τ z))
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm] at he
    norm_num at he
    exact he
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_left ho _)
  simpa only [ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _), divergence, T] using
    ENNReal.ofReal_le_ofReal (T.le_opNorm (c.force (t-τ) z))

open Adjoint in
theorem gaussian_absolute (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r) :
    Absolute volume (gaussian h w t r) := by
  let a : Plane := (distance h t r,0)
  let u := w (t-r)
  have hu : MemLp u 4 volume := (hd.velocity _ (past_mem hd ht (sub_le_self _ hr.le))).1
  have hk : Measurable (fun q : Plane × Plane => heatDensity r (q.1 - a - q.2)) :=
    (continuous_heatDensity r).measurable.comp
      ((measurable_fst.sub measurable_const).sub measurable_snd)
  refine ⟨hk.aestronglyMeasurable.smul hu.aestronglyMeasurable.comp_snd, ?_⟩
  let v := hu.aemeasurable.mk u
  have he : u =ᵐ[volume] v := hu.aemeasurable.ae_eq_mk
  have hv : Measurable v := hu.aemeasurable.measurable_mk
  let k (z : Plane) := ‖heatDensity r z‖ₑ
  let G (x : Plane) := ∫⁻ z, k z * ‖v (x-z)‖ₑ
  have hG : four G < ⊤ := by
    refine (four_young_one (continuous_heatDensity r).measurable.eNorm.aemeasurable hv.eNorm).trans_lt
      (ENNReal.mul_lt_top ?_ ?_)
    · have hi : Integrable (heatDensity r) :=
        Integrable.of_integral_ne_zero (by rw [integral_heatDensity hr]; exact one_ne_zero)
      exact hasFiniteIntegral_iff_eNorm.mp hi.hasFiniteIntegral
    rw [four_eNorm hv.aestronglyMeasurable]
    exact (hu.ae_eq he).eLpNorm_lt_top
  have hg (y : Plane) : (∫⁻ z, ‖gaussian h w t r y z‖ₑ) = G (y-a) := by
    unfold G
    rw [← lintegral_sub_left_eq_self (fun z => k z * ‖v (y-a-z)‖ₑ) (y-a)]
    refine lintegral_congr_ae (he.mono fun z hz => ?_)
    change ‖heatDensity r (y-a-z) • u z‖ₑ = _
    simp only [eNorm_smul, hz, sub_sub_cancel, k]
  simp_rw [hg]
  unfold four
  rw [lintegral_sub_right_eq_self (fun y => G y ^ 4) a]
  exact hG

theorem propagated_memLp (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r) :
    MemLp (propagated h w t r) 4 volume :=
  (gaussian_absolute hd ht hr).memLp

theorem rhs_memLp (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r) :
    MemLp (rhs h w c t r) 4 volume :=
  (((propagated_memLp hd ht hr).add
    (memLp_finsetSum' _ fun i _ => (first_delay hd ht hr i).memLp)).add
      (memLp_finsetSum' _ fun i _ =>
        memLp_finsetSum' _ fun j _ => (second_delay hd ht hr i j).memLp)).add
          (divergence_delay hd ht hr).memLp

theorem rhs_sub (h : Speed) (w : Flow) (c : Coefficients) (t r : ℝ) (y : Plane) :
    rhs h w c t r y - propagated h w t r y =
      (∑ i, total r (first h c t i) y) + (∑ i, ∑ j, total r (second h c t i j) y) +
        total r (divergence h c t) y := by
  simp only [rhs, Pi.add_apply, Finset.sum_apply]
  abel

theorem rhs_integrates (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r) :
    ∀ᵐ y, (∀ i, Integrates (Ioo 0 r) univ (first h c t i y) (total r (first h c t i) y)) ∧
      (∀ i j, Integrates (Ioo 0 r) univ (second h c t i j y) (total r (second h c t i j) y)) ∧
      Integrates (Ioo 0 r) univ (divergence h c t y) (total r (divergence h c t) y) := by
  exact (ae_all_iff.mpr (fun i => (first_delay hd ht hr i).integrates)).and
    ((ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => (second_delay hd ht hr i j).integrates)).and
      (divergence_delay hd ht hr).integrates)

theorem formula_of_ae_eq (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r)
    (he : w t =ᵐ[volume] rhs h w c t r) :
    ∀ᵐ y, WholeLinear.Formula h w c t r y := by
  filter_upwards [rhs_integrates hd ht hr, he] with y hy hey
  exact ⟨fun i => total r (first h c t i) y, fun i j => total r (second h c t i j) y,
    total r (divergence h c t) y, hy.1, hy.2.1, hy.2.2, by rw [hey, rhs_sub]⟩

/-! Testing the finite-delay formula. Put the shift on the source point,
so that the inner spatial test sees a translate of a stationary kernel. -/

variable {φ : Field}

private theorem test_add {u v : Field} (hφ : MemLp φ (4/3) volume)
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) :
    (∫ y, inner ℝ ((u+v) y) (φ y)) =
      (∫ y, inner ℝ (u y) (φ y)) + ∫ y, inner ℝ (v y) (φ y) := by
  have : ENNReal.HolderTriple 4 (4/3) 1 := Tested.conjugate
  simp only [Pi.add_apply, inner_add_left]
  exact integral_add (Tested.integrable_inner hu hφ) (Tested.integrable_inner hv hφ)

private theorem test_sum {u : Fin 2 → Field} (hφ : MemLp φ (4/3) volume)
    (hu : ∀ i, MemLp (u i) 4 volume) :
    (∫ y, inner ℝ ((∑ i, u i) y) (φ y)) = ∑ i, ∫ y, inner ℝ (u i y) (φ y) := by
  have : ENNReal.HolderTriple 4 (4/3) 1 := Tested.conjugate
  simp only [Finset.sum_apply, sum_inner]
  exact integral_finsetSum _ (fun i _ => Tested.integrable_inner (hu i) hφ)

theorem shift_eq (h : Speed) (t : ℝ) (y : Plane) (τ : ℝ) (z : Plane) :
    shift h t y τ z = y - (z + (distance h t τ,0)) := by
  rw [shift, sub_add_eq_sub_sub]

theorem gaussian_eq (h : Speed) (w : Flow) (t r : ℝ) (y z : Plane) :
    gaussian h w t r y z =
      Adjoint.heatDensity r (y - (z + (distance h t r,0))) • w (t-r) z := by
  rw [gaussian, sub_add_eq_sub_sub, sub_right_comm]

theorem rhs_pairing_lp (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r)
    (hφ : MemLp φ (4/3) volume) :
    (∫ y, inner ℝ (rhs h w c t r y) (φ y)) =
      (∫ z, ∫ y, inner ℝ (Adjoint.heatDensity r (y - (z + (distance h t r,0))) • w (t-r) z)
        (φ y)) +
      (∑ i, ∫ τ in Ioo 0 r, ∫ z, c.first i (t-τ) z *
        ∫ y, inner ℝ (Oseen.first i τ (y - (z + (distance h t τ,0)))) (φ y)) +
      (∑ i, ∑ j, ∫ τ in Ioo 0 r, ∫ z, c.second i j (t-τ) z *
        ∫ y, inner ℝ (Oseen.second i j τ (y - (z + (distance h t τ,0)))) (φ y)) +
      ∫ τ in Ioo 0 r, ∫ z, ∫ y, inner ℝ
        (Oseen.divergence τ (y - (z + (distance h t τ,0))) (c.force (t-τ) z)) (φ y) := by
  have h0 := propagated_memLp hd ht hr
  have h1 := first_delay hd ht hr
  have h2 := second_delay hd ht hr
  have h3 := divergence_delay hd ht hr
  have m1 := memLp_finsetSum' Finset.univ (fun i _ => (h1 i).memLp)
  have m2 (i) := memLp_finsetSum' Finset.univ (fun j _ => (h2 i j).memLp)
  have m2' := memLp_finsetSum' Finset.univ (fun i _ => m2 i)
  have hheat : (∫ y, inner ℝ (propagated h w t r y) (φ y)) =
      ∫ z, ∫ y, inner ℝ (gaussian h w t r y z) (φ y) :=
    (gaussian_absolute hd ht hr).fubini hφ
  rw [rhs, test_add hφ ((h0.add m1).add m2') h3.memLp, test_add hφ (h0.add m1) m2',
    test_add hφ h0 m1, test_sum hφ (fun i => (h1 i).memLp), test_sum hφ m2,
    hheat, h3.fubini hφ]
  simp_rw [fun i => test_sum hφ (fun j => (h2 i j).memLp), fun i => (h1 i).fubini hφ,
    fun i j => (h2 i j).fubini hφ]
  simp only [gaussian_eq, first, second, divergence, shift_eq, real_inner_smul_left,
    integral_const_mul]

/-- The tested velocity, in the order delay, source point, observation point.
The homogeneous term has just the two spatial integrations. -/
theorem rhs_pairing (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r)
    (hφ : SmoothTest univ φ) :
    (∫ y, inner ℝ (rhs h w c t r y) (φ y)) =
      (∫ z, ∫ y, inner ℝ (Adjoint.heatDensity r (y - (z + (distance h t r,0))) • w (t-r) z)
        (φ y)) +
      (∑ i, ∫ τ in Ioo 0 r, ∫ z, c.first i (t-τ) z *
        ∫ y, inner ℝ (Oseen.first i τ (y - (z + (distance h t τ,0)))) (φ y)) +
      (∑ i, ∑ j, ∫ τ in Ioo 0 r, ∫ z, c.second i j (t-τ) z *
        ∫ y, inner ℝ (Oseen.second i j τ (y - (z + (distance h t τ,0)))) (φ y)) +
      ∫ τ in Ioo 0 r, ∫ z, ∫ y, inner ℝ
        (Oseen.divergence τ (y - (z + (distance h t τ,0))) (c.force (t-τ) z)) (φ y) :=
  rhs_pairing_lp hd ht hr (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1)

open Vorticity in
theorem rhs_curl (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r)
    {g : Scalar} (hg : SmoothTest univ g) :
    (∫ y, curlTerm (rhs h w c t r y) g y) =
      (∫ z, ∫ y, curlTerm
        (Adjoint.heatDensity r (y - (z + (distance h t r,0))) • w (t-r) z) g y) +
      (∑ i, ∫ τ in Ioo 0 r, ∫ z, c.first i (t-τ) z *
        ∫ y, curlTerm (Oseen.first i τ (y - (z + (distance h t τ,0)))) g y) +
      (∑ i, ∑ j, ∫ τ in Ioo 0 r, ∫ z, c.second i j (t-τ) z *
        ∫ y, curlTerm (Oseen.second i j τ (y - (z + (distance h t τ,0)))) g y) +
      ∫ τ in Ioo 0 r, ∫ z, ∫ y, curlTerm
        (Oseen.divergence τ (y - (z + (distance h t τ,0))) (c.force (t-τ) z)) g y := by
  simp only [curlTerm_eq]
  exact rhs_pairing hd ht hr (Geometry.smoothTest_streamVelocity hg)

/-- Integrability in the remaining variables of exactly the terms in
`rhs_pairing`, including the scalar coefficients taken outside the spatial
test. This also allows combining the source integrals into a single sum. -/
theorem rhs_pairing_integrable (hd : Data I h w c) (ht : t ∈ I) (hr : 0 < r)
    (hφ : SmoothTest univ φ) :
    Integrable (fun z => ∫ y, inner ℝ
      (Adjoint.heatDensity r (y - (z + (distance h t r,0))) • w (t-r) z) (φ y)) ∧
    (∀ i, Integrable (fun p : ℝ × Plane => c.first i (t-p.1) p.2 *
      ∫ y, inner ℝ (Oseen.first i p.1 (y - (p.2 + (distance h t p.1,0)))) (φ y))
      ((delays r).prod volume)) ∧
    (∀ i j, Integrable (fun p : ℝ × Plane => c.second i j (t-p.1) p.2 *
      ∫ y, inner ℝ (Oseen.second i j p.1 (y - (p.2 + (distance h t p.1,0)))) (φ y))
      ((delays r).prod volume)) ∧
    Integrable (fun p : ℝ × Plane => ∫ y, inner ℝ
      (Oseen.divergence p.1 (y - (p.2 + (distance h t p.1,0))) (c.force (t-p.1) p.2)) (φ y))
      ((delays r).prod volume) := by
  have hm : MemLp φ (4/3) volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  refine ⟨?_, fun i => ?_, fun i j => ?_, ?_⟩
  · simpa only [gaussian_eq] using ((gaussian_absolute hd ht hr).test hm).integral_prod_right
  · simpa only [first, shift_eq, real_inner_smul_left, integral_const_mul] using
      ((first_delay hd ht hr i).test hm).integral_prod_right
  · simpa only [second, shift_eq, real_inner_smul_left, integral_const_mul] using
      ((second_delay hd ht hr i j).test hm).integral_prod_right
  · simpa only [divergence, shift_eq] using
      ((divergence_delay hd ht hr).test hm).integral_prod_right

end Finn.PlaneLinear
