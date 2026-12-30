-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteDecode

open Finn.Finite EnergyTest

/-! Recover the velocity and its spatial gradient from a single spacetime
L² class. The approximating sequence on a time slice may depend on time. -/

variable {Ω : Set Plane} {k : ℝ} {h : Speed} {b u φ : Flow} {F G : Stress}
  {x : Y Ω k}

private theorem pack_eq {f : ℝ × Plane → Triple} (hf : MemLp f 2 (cylinder Ω k)) :
    pack Ω k f = hf.toLp f := by
  simp [pack, hf]

private theorem smooth_mem {I : Set ℝ} (hφ : MildWeak.Smooth Ω I φ) :
    MemLp (Function.uncurry φ) 2 (cylinder Ω k) := by
  unfold EnergyTest.cylinder dx
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact).restrict _

private theorem triple_mem {f g v : ℝ × Plane → Vec}
    (hf : MemLp f 2 (cylinder Ω k)) (hg : MemLp g 2 (cylinder Ω k))
    (hv : MemLp v 2 (cylinder Ω k)) :
    MemLp (fun p => triple (f p) (g p) (v p)) 2 (cylinder Ω k) := by
  apply memLp_piLp_iff.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hv

theorem jet_mem (hφ : Test Ω (Iio k) φ) : MemLp (jet φ) 2 (cylinder Ω k) := by
  have ht := MildWeak.smooth_of_test hφ
  exact triple_mem (smooth_mem ht) (smooth_mem (ht.space 0)) (smooth_mem (ht.space 1))

theorem data_mem (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    (hf : MemLp (Function.uncurry F) 2 (cylinder Ω k)) :
    MemLp (data b F) 2 (cylinder Ω k) :=
  triple_mem hb.neg (hf.eval 0) (hf.eval 1)

theorem adj_mem (hh : MeasurableSpeed h) (hφ : Test Ω (Iio k) φ) :
    MemLp (adj h φ) 2 (cylinder Ω k) := by
  have ht := MildWeak.smooth_of_test hφ
  have h₀ := smooth_mem (k := k) (ht.space 0)
  have hd : MemLp (fun p : ℝ × Plane => h p.1 • Dx 0 (φ p.1) p.2) 2 (cylinder Ω k) := by
    refine h₀.of_le ((hh.1.comp measurable_fst).aestronglyMeasurable.smul
      h₀.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh.2 _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hh.2 _).2
  exact triple_mem ((smooth_mem ht.time).add hd) h₀.neg (smooth_mem (ht.space 1)).neg

/-- Fatou applied to the squared errors yields arbitrarily small spatial
errors for almost every time, simultaneously for all three components. -/
private theorem slice_convergence {f : ℕ → ℝ × Plane → Triple}
    (hf : ∀ n, MemLp (f n) 2 (cylinder Ω k))
    (hl : Tendsto (fun n => eLpNorm (f n) 2 (cylinder Ω k)) atTop (𝓝 0)) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 k), ∃ a : ℕ → ℕ,
      Tendsto (fun n => eLpNorm (fun y => f (a n) (s,y)) 2 (dx Ω)) atTop (𝓝 0) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let A (n : ℕ) (s : ℝ) := ∫⁻ y, ‖f n (s,y)‖ₑ ^ (2 : ℝ) ∂dx Ω
  have hm (n) : AEMeasurable (A n) (volume.restrict (Ioo 0 k)) :=
    ((hf n).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).lintegral_prod_right'
  have he (n) : (∫⁻ s in Ioo 0 k, A n s) = eLpNorm (f n) 2 (cylinder Ω k) ^ (2 : ℝ) := by
    rw [show eLpNorm (f n) 2 (cylinder Ω k) ^ (2 : ℝ) =
        ∫⁻ p, ‖f n p‖ₑ ^ (2 : ℝ) ∂cylinder Ω k by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
        (hf n).aestronglyMeasurable]
    exact (lintegral_prod _ ((hf n).aestronglyMeasurable.eNorm.pow_const _)).symm
  have hz : (∫⁻ s in Ioo 0 k, liminf (fun n => A n s) atTop) = 0 := by
    refine nonpos_iff_eq_zero.mp ((lintegral_liminf_le' hm).trans_eq ?_)
    simp_rw [he]
    simpa using (hl.ennrpow_const 2).liminf_eq
  filter_upwards [(lintegral_eq_zero_iff' (AEMeasurable.liminf hm)).mp hz,
    ae_all_iff.mpr (fun n => (hf n).aestronglyMeasurable.prodMk_left)] with s hs hm'
  obtain ⟨a,ha,_⟩ : ∃ a : ℕ → ℕ,
      Tendsto (fun n => A (a n) s) atTop (𝓝 (liminf (fun n => A n s) atTop)) ∧
      Tendsto a atTop atTop := exists_seq_tendsto_liminf
  change liminf (fun n => A n s) atTop = 0 at hs
  rw [hs] at ha
  refine ⟨a, ?_⟩
  simp_rw [fun n => eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness) (hm' (a n)), ENNReal.toReal_ofNat]
  simpa [A] using ha.ennrpow_const (1/2)

private theorem solenoidal_limit {q : ℕ → Field} {v : Field}
    (hq : ∀ n, DualMild.Probe Ω (q n)) (hv : MemLp v 2 (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (q n - v) 2 (dx Ω)) atTop (𝓝 0)) :
    Solenoidal Ω v := by
  intro ψ hψ
  let g : Field := fun y => WithLp.toLp 2 (fun i => Dx i ψ y)
  have hg : MemLp g 2 (dx Ω) := by
    refine memLp_piLp_iff.mpr fun i => ?_
    have hc : Continuous (Dx i ψ) :=
      (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport (μ := volume) (hψ.2.1.fderiv_apply ℝ (axis i))).restrict _
  have he (w : Field) : pairing Ω w g = ∫ y, ∑ i, w y i * Dx i ψ y ∂dx Ω := by
    simp [g, pairing, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [← he]
  refine tendsto_nhds_unique (DualMild.pairing_limit (fun n => DualMild.smooth_mem (hq n).1)
    hv hg hl) (tendsto_const_nhds.congr fun n => ?_)
  rw [he]
  exact ((Geometry.datum_of_smoothTest (hq n).1 (hq n).2).2 ψ hψ).symm

private theorem spatial_limit {q : ℕ → Field} {v : Field} {D : Force}
    (hq : ∀ n, DualMild.Probe Ω (q n)) (hv : MemLp v 2 (dx Ω)) (hd : MemLp D 2 (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (fun y =>
      triple (q n y) (Dx 0 (q n) y) (Dx 1 (q n) y) - triple (v y) (D y 0) (D y 1))
        2 (dx Ω)) atTop (𝓝 0)) :
    ZeroTrace Ω v D ∧ Solenoidal Ω v := by
  let err (n : ℕ) (y : Plane) :=
    triple (q n y) (Dx 0 (q n) y) (Dx 1 (q n) y) - triple (v y) (D y 0) (D y 1)
  have hvel : Tendsto (fun n => eLpNorm (q n - v) 2 (dx Ω)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze hl (fun _ => bot_le) fun n => ?_
    exact eLpNorm_mono ((DualMild.smooth_mem (hq n).1).sub hv).aestronglyMeasurable
      (fun y => PiLp.norm_apply_le (err n y) 0)
  refine ⟨⟨hv, hd, q, fun n => (hq n).1, hvel, ?_⟩, solenoidal_limit hq hv hvel⟩
  refine tendsto_const_nhds.squeeze hl (fun _ => bot_le) fun n => ?_
  have hg : MemLp (grad (q n)) 2 (dx Ω) :=
    memLp_pi_iff.mpr fun i => DualMild.smooth_mem (Tested.smooth_Dx (hq n).1 i)
  apply eLpNorm_mono (hg.sub hd).aestronglyMeasurable
  intro y
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (err n y))).mpr
  intro i
  fin_cases i
  · exact PiLp.norm_apply_le (err n y) 1
  · exact PiLp.norm_apply_le (err n y) 2

private theorem closure_trace (hx : x ∈ closure (Jets Ω k))
    (hu : MemLp (Function.uncurry u) 2 (cylinder Ω k))
    (hg : MemLp (Function.uncurry G) 2 (cylinder Ω k))
    (he : Finn.Finite.join u G = ⇑x) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 k), ZeroTrace Ω (u s) (G s) ∧ Solenoidal Ω (u s) := by
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp hx
  change ∀ n, ∃ ψ, Test Ω (Iio k) ψ ∧ z n = pack Ω k (jet ψ) at hz
  choose ψ hψ heq using hz
  have hm (n) := jet_mem (hψ n)
  have ht : Tendsto (fun n => eLpNorm (jet (ψ n) - ⇑x) 2 (cylinder Ω k)) atTop (𝓝 0) := by
    rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ (Lp.memLp x), Lp.toLp_coeFn]
    exact hl.congr fun n => (heq n).trans (pack_eq (hm n))
  filter_upwards [DualMild.slices hu, DualMild.slices hg,
    slice_convergence (fun n => (hm n).sub (Lp.memLp x)) ht] with s hs hd hs'
  obtain ⟨a,ha⟩ := hs'
  rw [← he] at ha
  exact spatial_limit (q := fun n => ψ (a n) s)
    (fun n => ⟨(MildWeak.smooth_of_test (hψ (a n))).probe.slice s, (hψ (a n)).2.2.2 s⟩)
    hs hd ha

private theorem inner_pack {f g : ℝ × Plane → Triple}
    (hf : MemLp f 2 (cylinder Ω k)) (hg : MemLp g 2 (cylinder Ω k)) :
    Integrable (fun p => inner ℝ (f p) (g p)) (cylinder Ω k) ∧
      (∫ p, inner ℝ (f p) (g p) ∂cylinder Ω k) =
        inner ℝ (pack Ω k f) (pack Ω k g) := by
  rw [pack_eq hf, pack_eq hg, L2.inner_def]
  have he : (fun p => inner ℝ (hf.toLp f p) (hg.toLp g p)) =ᵐ[cylinder Ω k]
      (fun p => inner ℝ (f p) (g p)) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hp hq
    rw [hp, hq]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr he, integral_congr_ae he.symm⟩

/-- Spatial integration by parts on the finite cylinder. Tests may
extend through its initial time. -/
private theorem term_zero (hu : MemLp (Function.uncurry u) 2 (cylinder Ω k))
    (hg : MemLp (Function.uncurry G) 2 (cylinder Ω k))
    (ht : ∀ᵐ s ∂volume.restrict (Ioo 0 k), ZeroTrace Ω (u s) (G s))
    (hφ : Test Ω (Iio k) φ) (i : Fin 2) :
    Integrable (DualMild.term u G φ i) (cylinder Ω k) ∧
    (∫ p, DualMild.term u G φ i p ∂cylinder Ω k) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h₁ := (MildWeak.smooth_of_test hφ).space i
  have h₂ := h₁.space i
  have hi : Integrable (DualMild.term u G φ i) (cylinder Ω k) :=
    (inner_integrable hu (smooth_mem h₂)).add (inner_integrable (hg.eval i) (smooth_mem h₁))
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ht] with s hs
  unfold DualMild.term
  rw [integral_add (inner_integrable hs.1 (h₂.probe.mem 2 s))
    (inner_integrable (hs.2.1.eval i) (h₁.probe.mem 2 s))]
  exact add_eq_zero_iff_neg_eq.mpr (DualMild.parts hs (h₁.probe.slice s) i).symm

private theorem inner_triple (v a c w d e : Vec) :
    inner ℝ (triple v a c) (triple w d e) =
      inner ℝ v w + inner ℝ a d + inner ℝ c e := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  rfl

private theorem density_eq :
    density h u b F φ =
      (fun p => inner ℝ (Finn.Finite.join u G p) (adj h φ p)) -
      (fun p => inner ℝ (data b F p) (jet φ p)) +
      DualMild.term u G φ 0 + DualMild.term u G φ 1 := by
  funext p
  simp only [Pi.add_apply, Pi.sub_apply, density, Finn.Finite.join, adj, data, jet,
    inner_triple, DualMild.term, MildWeak.space, lap, pair, grad, Fin.sum_univ_two,
    inner_add_right, inner_neg_left, inner_neg_right]
  ring

private theorem weak (hh : MeasurableSpeed h)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    (hf : MemLp (Function.uncurry F) 2 (cylinder Ω k)) (hx : Riesz Ω k h b F x)
    (hu : MemLp (Function.uncurry u) 2 (cylinder Ω k))
    (hg : MemLp (Function.uncurry G) 2 (cylinder Ω k))
    (ht : ∀ᵐ s ∂volume.restrict (Ioo 0 k), ZeroTrace Ω (u s) (G s))
    (he : Finn.Finite.join u G = ⇑x) (hφ : Test Ω (Iio k) φ) :
    Integrable (density h u b F φ) (cylinder Ω k) ∧
      (∫ p, density h u b F φ p ∂cylinder Ω k) = 0 := by
  have hm : MemLp (Finn.Finite.join u G) 2 (cylinder Ω k) := he.symm ▸ Lp.memLp x
  have hp : pack Ω k (Finn.Finite.join u G) = x := by
    rw [he, pack_eq (Lp.memLp x), Lp.toLp_coeFn]
  obtain ⟨ia,ea⟩ := inner_pack hm (adj_mem hh hφ)
  obtain ⟨id,ed⟩ := inner_pack (data_mem hb hf) (jet_mem hφ)
  obtain ⟨i₀,e₀⟩ := term_zero hu hg ht hφ 0
  obtain ⟨i₁,e₁⟩ := term_zero hu hg ht hφ 1
  rw [density_eq (G := G)]
  refine ⟨((ia.sub id).add i₀).add i₁, ?_⟩
  rw [integral_add' ((ia.sub id).add i₀) i₁, integral_add' (ia.sub id) i₀,
    integral_sub' ia id, ea, ed, e₀, e₁, hp, hx.2 φ hφ, sub_self, add_zero, add_zero]

-- Keep the solver's named arguments ho and hk. Decoding itself works for
-- arbitrary Ω and k since the jet closure encodes the boundary condition.
set_option linter.unusedVariables false in
/-- Decode the Riesz solution in the closure of the solenoidal jets.
The two derivative components give the weak gradient of the velocity,
and the first-order identity gives the weak equation up to time zero. -/
theorem raw (ho : IsOpen Ω) (hk : 0 < k) (hh : MeasurableSpeed h)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    (hf : MemLp (Function.uncurry F) 2 (cylinder Ω k)) (hx : Riesz Ω k h b F x) :
    ∃ u G, Raw Ω k h b F u G := by
  let v : Flow := fun s y => x (s,y) 0
  let D : Stress := fun s y i => x (s,y) i.succ
  have hv : MemLp (Function.uncurry v) 2 (cylinder Ω k) := (Lp.memLp x).eval_piLp 0
  have hd : MemLp (Function.uncurry D) 2 (cylinder Ω k) :=
    memLp_pi_iff.mpr fun i => (Lp.memLp x).eval_piLp i.succ
  have he : Finn.Finite.join v D = ⇑x := by
    funext p
    ext i
    fin_cases i <;> rfl
  have ht := closure_trace hx.1 hv hd he
  exact ⟨v, D, hv, hd, ht, fun _ hφ =>
    weak hh hb hf hx hv hd (ht.mono fun _ hs => hs.1) he hφ⟩

end Finn.FiniteDecode
