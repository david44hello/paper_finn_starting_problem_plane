-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestartNorm
public import Finn.RestartNormDual
public import Finn.Rigidity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestartNorm

/-! Section 6. Test the restart formula against smooth compact fields on
the exterior. The two stress terms have different input exponents in the
window estimates. We keep them separate until after propagation. -/

variable {K Ω : Set Plane} {T : Evolution} {a : ℝ} {h : Speed}
  {v w : Flow} {p q d : ℝ≥0∞} {s t B M U : ℝ}

/-- The two terms linear in the perturbation. -/
def crossStress (v w : Field) : Force := tensor v w + tensor w v

/-- The restart equation at late times, in duality with arbitrary smooth
compactly supported fields. The integrand is split using linearity of
the propagated divergence. Only scalar time integrability is required. -/
def Mild (K : Set Plane) (T : Evolution) (a : ℝ) (h : Speed) (v w : Flow) : Prop :=
  ∀ᶠ s in atTop, ∀ t : ℝ, t-s ∈ Ioc 0 1 → ∀ g : Field, SmoothTest (exterior K a) g →
    let L := fun f => pairing (exterior K a) f g
    let f := fun r => L (T.divergence a h t r (crossStress (v r) (w r)) +
      T.divergence a h t r (tensor (w r) (w r)))
    IntegrableOn f (Ioo s t) ∧
      L (w t) = L (T.forward a h t s (w s)) - ∫ r in Ioo s t, f r

/-- Hölder for a rank-one tensor, retaining membership of the matrix
field as well as the bound for its Euclidean size. -/
theorem tensor_bound {f g : Field} [p.HolderTriple q d]
    (hf : MemLp f p (dx Ω)) (hg : MemLp g q (dx Ω)) :
    MemLp (tensor f g) d (dx Ω) ∧
    tensorNorm Ω (tensor f g) d ≤ eLpNorm f p (dx Ω) * eLpNorm g q (dx Ω) := by
  refine ⟨memLp_pi_iff.mpr fun i => (hg.eval_piLp i).smul (r := d) hf, ?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (r := d) (p := p) (q := q)
    hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
  rw [eLpNorm_norm _ hf.aestronglyMeasurable, eLpNorm_norm _ hg.aestronglyMeasurable] at h
  simp only [tensorNorm, matrixSize_tensor]
  exact h

theorem cross_bound {f g : Field} (hp : 1 ≤ p)
    (hf : MemLp f ⊤ (dx Ω)) (hg : MemLp g p (dx Ω)) :
    MemLp (crossStress f g) p (dx Ω) ∧
    tensorNorm Ω (crossStress f g) p ≤
      (2 * eLpNorm f ⊤ (dx Ω)) * eLpNorm g p (dx Ω) := by
  obtain ⟨h₁,b₁⟩ := tensor_bound (d := p) hf hg
  obtain ⟨h₂,b₂⟩ := tensor_bound (d := p) hg hf
  have hc := h₁.add h₂
  refine ⟨hc, ?_⟩
  have hm : tensorNorm Ω (crossStress f g) p ≤
      eLpNorm ((fun y => matrixSize (tensor f g y)) + (fun y => matrixSize (tensor g f y)))
        p (dx Ω) := by
    refine eLpNorm_mono_real (Window.matrix_memLp hc).aestronglyMeasurable fun y => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ matrixSize _ from Real.sqrt_nonneg _)]
    exact Rigidity.matrixSize_add_le _ _
  rw [mul_comm] at b₂
  exact hm.trans ((eLpNorm_add_le hp).trans ((add_le_add b₁ b₂).trans_eq
    (by rw [two_mul, add_mul])))

private theorem dual_le_two (hq : 2 ≤ q) [q.HolderConjugate d] : d ≤ 2 := by
  rw [ENNReal.HolderConjugate.conj_eq (p := q) (q := d)]
  have h : (1 : ℝ≥0∞) ≤ q - 1 :=
    ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top (by norm_num; exact hq)
  exact (add_le_add le_rfl (ENNReal.inv_le_one.mpr h)).trans_eq (by norm_num)

/-- Move the two scalar majorants to lag time. The operator-valued
integrand itself need not have a strongly measurable L∞ representative. -/
private theorem integrated {g : Field} {V W : Flow} {k l : ℝ → ℝ≥0∞}
    (hq : 1 ≤ q) [q.HolderConjugate d] (hg : SmoothTest Ω g)
    (hk : Measurable k)
    (hV : ∀ r ∈ Ioo s t, eLpNorm (V r) q (dx Ω) ≤ k (t-r) * ENNReal.ofReal M)
    (hW : ∀ r ∈ Ioo s t, eLpNorm (W r) q (dx Ω) ≤ l (t-r) * ENNReal.ofReal (M^2)) :
    ‖∫ r in Ioo s t, pairing Ω (V r + W r) g‖ₑ ≤
      ((∫⁻ u in Ioo 0 (t-s), k u) * ENNReal.ofReal M +
       (∫⁻ u in Ioo 0 (t-s), l u) * ENNReal.ofReal (M^2)) * eLpNorm g d (dx Ω) := by
  have hgm : MemLp g d (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  have hs : (fun u => t-u) ⁻¹' Ioo 0 (t-s) = Ioo s t := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [← lintegral_mul_const' _ k ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ l ENNReal.ofReal_ne_top,
    ← lintegral_add_left (hk.fun_mul (measurable_const (a := ENNReal.ofReal M))),
    ← lintegral_mul_const' _ _ hgm.eLpNorm_lt_top.ne,
    ← (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage_emb
      (measurableEmbedding_subLeft t) _ (Ioo 0 (t-s)), hs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (pairing_le (q := q) (p := d) Ω _ g).trans
    (mul_le_mul_left ((eLpNorm_add_le hq).trans (add_le_add (hV r hr) (hW r hr))) _)

theorem absorb {A D z : ℝ} {X Y : ℝ≥0∞} (hA : 0 ≤ A) (hz : 0 ≤ z)
    (hB : A * D ≤ B) (hX : X ≤ ENNReal.ofReal D * Y) :
    ENNReal.ofReal (A * z) * X ≤ ENNReal.ofReal (B * z) * Y := by
  refine (mul_le_mul_right hX _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hA hz), mul_right_comm A z D]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB hz)) _

theorem enlarge {A z : ℝ} {X Y : ℝ≥0∞} (hz : 0 ≤ z) (hB : A ≤ B) (hX : X ≤ Y) :
    ENNReal.ofReal (A * z) * X ≤ ENNReal.ofReal (B * z) * Y :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB hz)) hX

/-- A single pair of exponents. The threshold for B is independent of
the window and of the size of the perturbation on the half-open interval. -/
private theorem step (ho : IsOpen (exterior K a)) (hw : Window K T)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hv : ∀ᶠ r in atTop, eLpNorm (v r) ⊤ (dx (exterior K a)) ≤ ENNReal.ofReal U)
    (hc : WeakContinuous (exterior K a) w)
    (hsol : ∀ r ≥ 0, Solenoidal (exterior K a) (w r))
    (hm : Mild K T a h v w) (hp : 4 ≤ p.toReal) (hpq : p ≤ q) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ s in atTop, ∀ t : ℝ, t-s ∈ Ioc 0 1 →
      ∀ M : ℝ, 0 ≤ M →
      (∀ r ∈ Ico s t, eLpNorm (w r) p (dx (exterior K a)) ≤ ENNReal.ofReal M) →
      eLpNorm (w t) q (dx (exterior K a)) ≤
        ENNReal.ofReal (B * decay (t-s) p.toReal q 0) * eLpNorm (w s) p (dx (exterior K a)) +
        (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * decay u p.toReal q (1/2))) *
          ENNReal.ofReal M +
        (∫⁻ u in Ioo 0 (t-s), ENNReal.ofReal (B * decay u (p.toReal/2) q (1/2))) *
          ENNReal.ofReal (M^2) := by
  have ep : ENNReal.ofReal p.toReal = p :=
    ENNReal.ofReal_toReal (by rintro rfl; norm_num at hp)
  have hp₂ : 2 ≤ p := by
    simpa only [ENNReal.ofReal_ofNat, ep] using
      ENNReal.ofReal_le_ofReal (show 2 ≤ p.toReal by linarith)
  have hp₁ := (show (1 : ℝ≥0∞) ≤ 2 by norm_num).trans hp₂
  have hq := hp₂.trans hpq
  have hq₁ := hp₁.trans hpq
  have hpq' : ENNReal.ofReal (p.toReal/2) ≤ q :=
    (ENNReal.ofReal_le_ofReal (by linarith : p.toReal/2 ≤ p.toReal)).trans (ep.le.trans hpq)
  have he : Real.HolderTriple p.toReal p.toReal (p.toReal/2) := by
    constructor
    · rw [inv_div, div_eq_mul_inv, two_mul]
    · linarith
    · linarith
  have : p.HolderTriple p (ENNReal.ofReal (p.toReal/2)) := by
    simpa only [ep] using he.ennrealOfReal
  let d := ENNReal.conjExponent q
  have : q.HolderConjugate d := .conjExponent hq₁
  obtain ⟨A,hA,hlin⟩ := hw 1 one_pos p.toReal (by linarith) q (ep.le.trans hpq)
  obtain ⟨C,_,hquad⟩ := hw 1 one_pos (p.toReal/2) (by linarith) q hpq'
  simp only [ep] at hlin
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hv
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (A * (2 * U)),
    eventually_ge_atTop C] with B hBA hBU hBC
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop s₀, hm] with s hs hs' hm'
  intro t hst M hM hbound
  let Ω := exterior K a
  have hst' := sub_pos.mp hst.1
  have hwp (r) (hr : r ∈ Ico s t) : MemLp (w r) p (dx Ω) :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp₁)).mpr
      ((hbound r hr).trans_lt ENNReal.ofReal_lt_top)
  have hstart := ((hlin a ha h hh s t hst).1 (w s) (hwp s ⟨le_rfl, hst'⟩) (hsol s hs)).1
  have hlag (r) (hr : r ∈ Ioo s t) : t-r ∈ Ioc 0 1 :=
    ⟨sub_pos.mpr hr.2, (sub_le_sub_left hr.1.le t).trans hst.2⟩
  apply norm_le_of_smooth ho (hc.1 t (hs.trans hst'.le)) (dual_le_two (d := d) hq)
  intro g hg
  have heq := (hm' t hst g hg).2
  dsimp only at heq
  rw [heq]
  refine eNorm_sub_le.trans ?_
  rw [add_assoc, add_mul]
  refine add_le_add ((pairing_le (q := q) (p := d) Ω _ g).trans
    (mul_le_mul_left (hstart.trans (enlarge ?_ hBA le_rfl)) _)) ?_
  · exact Real.rpow_nonneg hst.1.le _
  refine integrated (V := fun r => T.divergence a h t r (crossStress (v r) (w r)))
    (W := fun r => T.divergence a h t r (tensor (w r) (w r)))
    hq₁ hg (by unfold decay; fun_prop) ?_ ?_
  · intro r hr
    have hv' := hs₀ r (hs'.trans hr.1.le)
    have hvr : MemLp (v r) ⊤ (dx Ω) :=
      (memLp_iff_eLpNorm_of_pos (by simp)).mpr (hv'.trans_lt ENNReal.ofReal_lt_top)
    have hr' : r ∈ Ico s t := ⟨hr.1.le,hr.2⟩
    obtain ⟨hF,hsize⟩ := cross_bound hp₁ hvr (hwp r hr')
    refine ((hlin a ha h hh r t (hlag r hr)).2 (by linarith) _ hF).trans
      (absorb hA.le (Real.rpow_nonneg (hlag r hr).1.le _) hBU (hsize.trans ?_))
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul' (mul_le_mul_right hv' _) (hbound r hr')
  · intro r hr
    have hr' : r ∈ Ico s t := ⟨hr.1.le,hr.2⟩
    obtain ⟨hF,hsize⟩ := tensor_bound (d := ENNReal.ofReal (p.toReal/2)) (hwp r hr') (hwp r hr')
    refine ((hquad a ha h hh r t (hlag r hr)).2 (by linarith) _ hF).trans
      (enlarge (Real.rpow_nonneg (hlag r hr).1.le _) hBC (hsize.trans ?_))
    rw [sq, ENNReal.ofReal_mul hM]
    exact mul_le_mul' (hbound r hr') (hbound r hr')

/-- The Section 6 bounds with a common constant and starting threshold.
Solenoidality is the domain condition for forward evolution. Weak continuity
supplies the L² representatives at the observation times. -/
theorem estimates (hK : IsCompact K) (hw : Window K T)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hv : ∃ U : ℝ, ∀ᶠ r in atTop, eLpNorm (v r) ⊤ (dx (exterior K a)) ≤ ENNReal.ofReal U)
    (hc : WeakContinuous (exterior K a) w)
    (hsol : ∀ r ≥ 0, Solenoidal (exterior K a) (w r))
    (hm : Mild K T a h v w) : Estimates (exterior K a) w := by
  have ho : IsOpen (exterior K a) :=
    (hK.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl
  obtain ⟨U,hU⟩ := hv
  have h44 := step (p := 4) (q := 4) ho hw ha hh hU hc hsol hm (by norm_num) le_rfl
  have h48 := step (p := 4) (q := 8) ho hw ha hh hU hc hsol hm (by norm_num) (by norm_num)
  have h8 := step (p := 8) (q := ⊤) ho hw ha hh hU hc hsol hm (by norm_num) le_top
  obtain ⟨B,hB,b44,b48,b8⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (h44.and (h48.and h8))).exists
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 (b44.and (b48.and b8))
  refine ⟨B,hB,s₀,?_⟩
  intro s hs t hst p q hpq
  obtain ⟨e44,e48,e8⟩ := hs₀ s hs
  rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e44 t hst
  · exact e48 t hst
  · exact e8 t hst

end Finn.RestartNorm


