-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.DualMildSpace
public import Finn.PlaneUniqueTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.EnergyVariational

open EnergyTest

open Vorticity

/-! Fixed spatial tests and their closure in the velocity-gradient norm.
No time regularity of the approximating sequence is needed. -/

/-- Ordinary solenoidal graph density on one fixed domain. -/
def GraphDensity (Ω : Set Plane) : Prop :=
  ∀ (v : Field) (D : Force), ZeroTrace Ω v D → Solenoidal Ω v →
    ∃ f : ℕ → Field, (∀ n, SmoothTest Ω (f n) ∧ ∀ y, divV (f n) y = 0) ∧
      Tendsto (fun n => eLpNorm (f n - v) 2 (dx Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (grad (f n) - D) 2 (dx Ω)) atTop (𝓝 0)

variable {Ω : Set Plane} {r s t : ℝ} {d : Speed} {u b c e : Flow} {F G : Stress}
  {v : Field} {D : Force}

def col (G : Stress) (i : Fin 2) : Flow := fun t y => G t y i

/-- The two loads paired with the columns of the gradient of a test. -/
def load₀ (d : Speed) (u : Flow) (F G : Stress) : Flow :=
  fun t y => d t • u t y - F t y 0 - G t y 0

def load₁ (F G : Stress) : Flow := fun t y => -(F t y 1) - G t y 1

theorem loads_mem (hd : Measurable d) (hd' : ∀ t, |d t| ≤ 1)
    (hu : Admissible Ω r u G) (hF : MemLp (Function.uncurry F) 2 (cylinder Ω r)) :
    MemLp (Function.uncurry (load₀ d u F G)) 2 (cylinder Ω r) ∧
    MemLp (Function.uncurry (load₁ F G)) 2 (cylinder Ω r) := by
  have hm : MemLp (fun p : ℝ × Plane => d p.1 • u p.1 p.2) 2 (cylinder Ω r) := by
    refine (DualMild.admissible_mem hu).norm.mono'
      ((hd.comp measurable_fst).aestronglyMeasurable.smul hu.meas) ?_
    filter_upwards with p
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd' _)
  exact ⟨(hm.sub (hF.eval 0)).sub (hu.grad.eval 0), (hF.eval 1).neg.sub (hu.grad.eval 1)⟩

private theorem dx_smul (hv : SmoothTest Ω v) (a : ℝ) (i : Fin 2) :
    Dx i (a • v) = a • Dx i v := by
  funext y
  rw [Dx, fderiv_const_smul (hv.1.differentiable (by simp) y)]
  rfl

private theorem separated_test {η : Speed} (hη : TimeTest (Ioo 0 r) η)
    (hv : SmoothTest Ω v) (hdiv : ∀ y, divV v y = 0) :
    Test Ω (Ioo 0 r) (fun t => η t • v) := by
  have hc : IsCompact (tsupport η ×ˢ tsupport v) := hη.2.1.prod hv.2.1
  have hs : tsupport (Function.uncurry (fun t => η t • v)) ⊆ tsupport η ×ˢ tsupport v := by
    refine closure_minimal (fun p hp => ?_) hc.isClosed
    change η p.1 • v p.2 ≠ 0 at hp
    exact ⟨subset_tsupport _ (left_ne_zero_of_smul hp), subset_tsupport _ (right_ne_zero_of_smul hp)⟩
  refine ⟨(hη.1.comp contDiff_fst).smul (hv.1.comp contDiff_snd),
    hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans (prod_mono hη.2.2 hv.2.2), ?_⟩
  intro t y
  simp only [divV, dx_smul hv, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [show ∑ i, Dx i v y i = 0 from hdiv y, mul_zero]

private def separated (u b c e : Flow) (η : Speed) (v : Field) (p : ℝ × Plane) :=
  deriv η p.1 * inner ℝ (u p.1 p.2) (v p.2) + η p.1 *
    (inner ℝ (b p.1 p.2) (v p.2) + inner ℝ (c p.1 p.2) (Dx 0 v p.2) +
      inner ℝ (e p.1 p.2) (Dx 1 v p.2))

private theorem separated_zero (hu : Admissible Ω r u G) (heq : Forced Ω r d u b F)
    {η : Speed} (hη : TimeTest (Ioo 0 r) η) (hv : SmoothTest Ω v)
    (hdiv : ∀ y, divV v y = 0) :
    let L := separated u b (load₀ d u F G) (load₁ F G) η v
    Integrable L (volume.prod (dx Ω)) ∧ (∫ p, L p ∂volume.prod (dx Ω)) = 0 := by
  let φ : Flow := fun t => η t • v
  have ht : Test Ω (Ioo 0 r) φ := separated_test hη hv hdiv
  obtain ⟨hi,he⟩ := heq φ ht
  obtain ⟨i₀,e₀⟩ := DualMild.term_zero hu ht 0
  obtain ⟨i₁,e₁⟩ := DualMild.term_zero hu ht 1
  have hex : separated u b (load₀ d u F G) (load₁ F G) η v =
      density d u b F φ - DualMild.term u G φ 0 - DualMild.term u G φ 1 := by
    funext p
    have ht' : deriv (fun t => η t • v p.2) p.1 = deriv η p.1 • v p.2 :=
      ((hη.1.differentiable (by simp) p.1).hasDerivAt.smul_const (v p.2)).deriv
    simp only [Pi.sub_apply, density, ht', DualMild.term, MildWeak.space, lap, pair, grad,
      Fin.sum_univ_two, φ, dx_smul hv, Pi.smul_apply, separated, load₀, load₁,
      inner_add_right, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right]
    ring
  dsimp only
  rw [hex]
  refine ⟨(hi.sub i₀).sub i₁, ?_⟩
  rw [integral_sub' (hi.sub i₀) i₁, integral_sub' hi i₀, he, e₀, e₁, sub_zero, sub_zero]



private theorem pairing_int (hb : MemLp (Function.uncurry b) 2 (cylinder Ω r))
    (hv : MemLp v 2 (dx Ω)) :
    Integrable (fun x => pairing Ω (b x) v) (volume.restrict (Ioo 0 r)) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (inner_integrable hb (hv.comp_snd _)).integral_prod_left

private theorem scalar_equation (hu : Admissible Ω r u G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω r))
    (hc : MemLp (Function.uncurry c) 2 (cylinder Ω r))
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω r))
    (hv : SmoothTest Ω v)
    (htest : ∀ η, TimeTest (Ioo 0 r) η →
      Integrable (separated u b c e η v) (volume.prod (dx Ω)) ∧
      (∫ p, separated u b c e η v p ∂volume.prod (dx Ω)) = 0)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ r) :
    pairing Ω (u t) v - pairing Ω (u s) v =
      (∫ x in Ioo s t, pairing Ω (b x) v) + (∫ x in Ioo s t, pairing Ω (c x) (Dx 0 v)) +
        ∫ x in Ioo s t, pairing Ω (e x) (Dx 1 v) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hv' := DualMild.smooth_mem hv
  have hD (i) := DualMild.smooth_mem (Tested.smooth_Dx hv i)
  have i₀ := pairing_int hb hv'
  have i₁ := pairing_int hc (hD 0)
  have i₂ := pairing_int he (hD 1)
  have hle := Measure.restrict_mono_set (volume : Measure ℝ) (Ioo_subset_Ioo hs ht)
  rw [← integral_add' (i₀.mono_measure hle) (i₁.mono_measure hle),
    ← integral_add' ((i₀.mono_measure hle).add (i₁.mono_measure hle)) (i₂.mono_measure hle)]
  apply PlaneUnique.weak_integral (hu.weak v hv') ((i₀.add i₁).add i₂) _ s t hs hst ht
  intro η hη
  obtain ⟨hi,hz⟩ := htest η hη
  rw [integral_prod _ hi] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  have ha : ∀ᵐ x ∂volume, x ∈ Ioo 0 r →
      MemLp (b x) 2 (dx Ω) ∧ MemLp (c x) 2 (dx Ω) ∧ MemLp (e x) 2 (dx Ω) :=
    (ae_restrict_iff' measurableSet_Ioo).mp
      ((DualMild.slices hb).and ((DualMild.slices hc).and (DualMild.slices he)))
  filter_upwards [ha] with x hx
  by_cases hx' : x ∈ Ioo 0 r
  · obtain ⟨ib,ic,ie⟩ := hx hx'
    have ih := inner_integrable (hu.mem (Ioo_subset_Icc_self hx')) hv'
    have ia := inner_integrable ib hv'
    have ij := inner_integrable ic (hD 0)
    have ik := inner_integrable ie (hD 1)
    simp only [separated, pairing, Pi.add_apply]
    rw [← integral_add' ia ij, ← integral_add' (ia.add ij) ik,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (ih.const_mul _) (((ia.add ij).add ik).const_mul _)]
    rfl
  · have hzero := image_eq_zero_of_notMem_tsupport (f := η) (x := x)
      (fun h => hx' (hη.2.2 h))
    simp [separated, hzero, hη.dt_zero hx']

/-- The weak equation integrated between any two specified times,
including either endpoint, for a fixed solenoidal spatial test. -/
theorem smooth_increment (hu : Admissible Ω r u G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω r))
    (hc : MemLp (Function.uncurry (load₀ d u F G)) 2 (cylinder Ω r))
    (he : MemLp (Function.uncurry (load₁ F G)) 2 (cylinder Ω r))
    (heq : Forced Ω r d u b F) (hv : SmoothTest Ω v) (hdiv : ∀ y, divV v y = 0)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ r) :
    pairing Ω (u t) v - pairing Ω (u s) v =
      (∫ x in Ioo s t, pairing Ω (b x) v) +
      (∫ x in Ioo s t, pairing Ω (load₀ d u F G x) (Dx 0 v)) +
        ∫ x in Ioo s t, pairing Ω (load₁ F G x) (Dx 1 v) :=
  scalar_equation hu hb hc he hv (fun _ hη => separated_zero hu heq hη hv hdiv) hs hst ht



private theorem lifted_limit {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℕ → Field}
    (hf : ∀ n, MemLp (f n) 2 (dx Ω)) (hv : MemLp v 2 (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (f n - v) 2 (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((f n - v) ∘ Prod.snd) 2 (μ.prod (dx Ω))) atTop (𝓝 0) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let C := μ univ ^ (1 / (2:ℝ≥0∞)).toReal
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (measure_ne_top _ _)
  have hm := ENNReal.Tendsto.const_mul hl (Or.inr hC)
  rw [mul_zero] at hm
  refine hm.congr fun n => ?_
  have hmeas : AEStronglyMeasurable (f n - v) (Measure.map Prod.snd (μ.prod (dx Ω))) := by
    rw [Measure.map_snd_prod]
    exact ((hf n).sub hv).aestronglyMeasurable.smul_measure _
  rw [← eLpNorm_map_measure hmeas measurable_snd.aemeasurable, Measure.map_snd_prod,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by finiteness)]
  rfl

private theorem time_pairing_limit {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℕ → Field}
    (hb : MemLp (Function.uncurry b) 2 (μ.prod (dx Ω)))
    (hf : ∀ n, MemLp (f n) 2 (dx Ω)) (hv : MemLp v 2 (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (f n - v) 2 (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, pairing Ω (b x) (f n) ∂μ) atTop
      (𝓝 (∫ x, pairing Ω (b x) v ∂μ)) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have he (w : Field) (hw : MemLp w 2 (dx Ω)) :
      (∫ x, pairing Ω (b x) w ∂μ) = inner ℝ (hb.toLp _) ((hw.comp_snd μ).toLp _) := by
    rw [L2.inner_def]
    refine (integral_prod _ (inner_integrable hb (hw.comp_snd μ))).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [hb.coeFn_toLp, (hw.comp_snd μ).coeFn_toLp] with p hp hq
    rw [hp,hq]
  simp_rw [fun n => he (f n) (hf n), he v hv]
  apply Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (hf n).comp_snd μ)
    _ (hv.comp_snd μ)).mpr (lifted_limit hf hv hl)

private theorem column_limit {f : ℕ → Field} (hf : ∀ n, SmoothTest Ω (f n))
    (hD : MemLp D 2 (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (grad (f n) - D) 2 (dx Ω)) atTop (𝓝 0)) (i : Fin 2) :
    Tendsto (fun n => eLpNorm (Dx i (f n) - fun y => D y i) 2 (dx Ω)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze hl (fun _ => bot_le) fun n => ?_
  exact eLpNorm_mono ((DualMild.smooth_mem (Tested.smooth_Dx (hf n) i)).sub
    (hD.eval i)).aestronglyMeasurable (fun y => norm_le_pi_norm ((grad (f n) - D) y) i)

theorem pairing_swap (Ω : Set Plane) (v w : Field) :
    pairing Ω v w = pairing Ω w v :=
  integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

/-- The drift does no work on a zero-trace field. This argument uses the
ordinary graph closure from ZeroTrace, even without solenoidality. -/
theorem drift_zero (hz : ZeroTrace Ω v D) (i : Fin 2) :
    pairing Ω v (fun y => D y i) = 0 := by
  obtain ⟨hv,hD,f,hf,hl,hd⟩ := hz
  have hz' : ZeroTrace Ω v D := ⟨hv,hD,f,hf,hl,hd⟩
  have h₁ := DualMild.pairing_limit (fun n => DualMild.smooth_mem (hf n)) hv (hD.eval i) hl
  have h₂ := (DualMild.pairing_limit (fun n => DualMild.smooth_mem (Tested.smooth_Dx (hf n) i))
    (hD.eval i) hv (column_limit hf hD hd i)).neg
  have he := tendsto_nhds_unique h₁ (h₂.congr fun n => by
    rw [pairing_swap Ω (Dx i (f n)) v, pairing_swap Ω (f n), DualMild.parts hz' (hf n) i])
  rw [pairing_swap Ω _ v] at he
  linarith

/-- Pass the integrated scalar equation to a fixed element of the
solenoidal graph. The two times need no trace or gradient data. -/
theorem graph_increment (hdens : GraphDensity Ω) (hu : Admissible Ω r u G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω r))
    (hc : MemLp (Function.uncurry (load₀ d u F G)) 2 (cylinder Ω r))
    (he : MemLp (Function.uncurry (load₁ F G)) 2 (cylinder Ω r))
    (heq : Forced Ω r d u b F) (hz : ZeroTrace Ω v D) (hsol : Solenoidal Ω v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ r) :
    pairing Ω (u t) v - pairing Ω (u s) v =
      (∫ x in Ioo s t, pairing Ω (b x) v) +
      (∫ x in Ioo s t, pairing Ω (load₀ d u F G x) (fun y => D y 0)) +
        ∫ x in Ioo s t, pairing Ω (load₁ F G x) (fun y => D y 1) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  obtain ⟨f,hf,hl,hD⟩ := hdens v D hz hsol
  have hm (n) := DualMild.smooth_mem (hf n).1
  have hd (i) (n) := DualMild.smooth_mem (Tested.smooth_Dx (hf n).1 i)
  have hlim (x) (hx : x ∈ Icc 0 r) :
      Tendsto (fun n => pairing Ω (u x) (f n)) atTop (𝓝 (pairing Ω (u x) v)) := by
    simp_rw [pairing_swap Ω (u x)]
    exact DualMild.pairing_limit hm hz.1 (hu.mem hx) hl
  have hle := Measure.prod_mono (Measure.restrict_mono_set (volume : Measure ℝ)
    (Ioo_subset_Ioo hs ht)) (le_refl (dx Ω))
  have hcol := column_limit (fun n => (hf n).1) hz.2.1 hD
  have l₀ := time_pairing_limit (hb.mono_measure hle) hm hz.1 hl
  have l₁ := time_pairing_limit (hc.mono_measure hle) (hd 0) (hz.2.1.eval 0) (hcol 0)
  have l₂ := time_pairing_limit (he.mono_measure hle) (hd 1) (hz.2.1.eval 1) (hcol 1)
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hlim t ⟨hs.trans hst,ht⟩).sub (hlim s ⟨hs,hst.trans ht⟩)) ((l₀.add l₁).add l₂)
    (Eventually.of_forall fun n => smooth_increment hu hb hc he heq (hf n).1 (hf n).2 hs hst ht)


end Finn.EnergyVariational
