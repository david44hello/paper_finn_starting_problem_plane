-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.VolterraJointSmooth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraJoint

open EnergyTest VolterraBridge

/-! Dependence of the forward orbit on the solenoidal datum. The velocity
bound is uniform on the closed clock interval. The gradient bound is
used at each strictly positive lag. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a r x k : ℝ} {h : Speed} {f g : Field} {v u : Flow} {G H : Stress}

theorem datum_sub (hf : Datum Ω f) (hg : Datum Ω g) : Datum Ω (f-g) :=
  ⟨hf.1.sub hg.1,by simpa only [neg_one_smul,sub_eq_add_neg] using
    Lift.solenoidal_add_smul hf hg (-1)⟩

theorem pairing_sub {w : Field} (hf : MemLp f 2 (dx Ω)) (hg : MemLp g 2 (dx Ω))
    (hw : MemLp w 2 (dx Ω)) :
    pairing Ω (f-g) w = pairing Ω f w - pairing Ω g w := by
  simp only [pairing,Pi.sub_apply,inner_sub_left]
  exact integral_sub (inner_integrable hf hw) (inner_integrable hg hw)

private theorem grad_sub (ho : IsOpen Ω) {w : Field} (hf : ContDiffOn ℝ 1 f Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hw : ContDiffOn ℝ 1 w Ω) (he : f-g =ᵐ[dx Ω] w) :
    grad f - grad g =ᵐ[dx Ω] grad w := by
  have he' := Measure.eqOn_open_of_ae_eq he ho (hf.sub hg).continuousOn hw.continuousOn
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  have heq : f-g =ᶠ[𝓝 y] w := (ho.eventually_mem hy).mono fun _ hz => he' hz
  have hf' := (hf.differentiableOn one_ne_zero y hy).differentiableAt (ho.mem_nhds hy)
  have hg' := (hg.differentiableOn one_ne_zero y hy).differentiableAt (ho.mem_nhds hy)
  funext i
  simp only [Pi.sub_apply, grad, Dx, ← heq.fderiv_eq, fderiv_sub hf' hg']
  rfl

namespace Operators

variable (A : Operators K T P)
include A

/-- Duality against the dense solenoidal probes supplies linearity
on L² classes without any assumption on raw representatives. -/
theorem forward_sub (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hd : DualMild.Density (exterior K a)) (r : ℝ) (hx : 0 < x)
    (hf : Datum (exterior K a) f) (hg : Datum (exterior K a) g) :
    T.forward a h (x+r) r f - T.forward a h (x+r) r g =ᵐ[dx (exterior K a)]
      T.forward a h (x+r) r (f-g) := by
  have hlt := lt_add_of_pos_left r hx
  have hu := DualMild.forward_datum A.window A.compose ha hh hlt hf
  have hv := DualMild.forward_datum A.window A.compose ha hh hlt hg
  have hw := DualMild.forward_datum A.window A.compose ha hh hlt (datum_sub hf hg)
  refine DualMild.eq_of_probes hd (datum_sub hu hv) hw fun q hq => ?_
  have ht := Geometry.datum_of_smoothTest hq.1 hq.2
  have hm := (Tested.velocity_mem A.window (by norm_num) (by finiteness) ha hh hlt ht.1 ht.2).2
  rw [pairing_sub hu.1 hv.1 (DualMild.smooth_mem hq.1),
    DualMild.initial_pair A.window A.dual A.project ha hh hlt hq hf,
    DualMild.initial_pair A.window A.dual A.project ha hh hlt hq hg,
    DualMild.initial_pair A.window A.dual A.project ha hh hlt hq (datum_sub hf hg)]
  simp only [DualMild.orbit, sub_sub_cancel]
  exact (pairing_sub hf.1 hg.1 hm).symm

theorem sub (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hd : DualMild.Density (exterior K a))
    (hf : Datum (exterior K a) f) (hg : Datum (exterior K a) g)
    (hv : Orbit K T a h r f v G) (hu : Orbit K T a h r g u H) :
    Orbit K T a h r (f-g) (v-u) (G-H) := by
  refine ⟨hv.meas.sub hu.meas,hv.gradMeas.sub hu.gradMeas,hv.initial.sub hu.initial,
    fun t ht => ((hv.velocity t ht).sub (hu.velocity t ht)).trans
      (A.forward_sub ha hh hd r ht hf hg),fun t ht => ?_⟩
  exact ((hv.gradient t ht).sub (hu.gradient t ht)).trans
    (grad_sub (open_domain A.body a) (A.smooth ha hh hf r ht) (A.smooth ha hh hg r ht)
      (A.smooth ha hh (datum_sub hf hg) r ht) (A.forward_sub ha hh hd r ht hf hg))

theorem gradient_bound (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (r : ℝ) (hx : 0 < x) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f v G}, Datum (exterior K a) f → Orbit K T a h r f v G →
      eLpNorm (G x) 2 (dx (exterior K a)) ≤ C * eLpNorm f 2 (dx (exterior K a)) := by
  have hlow := Window.duhamelLow A.stokes A.helmholtz A.compose A.weighted A.formulas
  obtain ⟨L,_,hb⟩ := Window.diagonal_gradient A.weighted hlow false hx
    (by norm_num : (1:ℝ) < 2) le_rfl
  refine ⟨ENNReal.ofReal (L * x ^ (-(1/2:ℝ))),ENNReal.ofReal_lt_top,?_⟩
  intro w l D hw hl
  have hb' := hb a ha h hh r w (by simpa [Window.velocity,Datum] using hw) x ⟨hx,le_rfl⟩
  simp only [Window.output, Window.flow, Bool.false_eq_true, ↓reduceIte,
    ENNReal.ofReal_ofNat,add_comm r x] at hb'
  rw [eLpNorm_congr_ae (hl.gradient x hx)]
  refine le_trans ?_ hb'
  have hm : Measurable (grad (T.forward a h (x+r) r w)) :=
    Measurable.of_eval fun i => measurable_fderiv_apply_const ℝ _ (axis i)
  apply eLpNorm_mono hm.aestronglyMeasurable
  intro y
  rw [Real.norm_of_nonneg (show 0 ≤ matrixSize _ from Real.sqrt_nonneg _)]
  exact Extension.norm_le_matrixSize _

theorem gradient_mem (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : Datum (exterior K a) f) (hv : Orbit K T a h r f v G) (hx : 0 < x) :
    MemLp (G x) 2 (dx (exterior K a)) := by
  obtain ⟨_,hc,hb⟩ := A.gradient_bound ha hh r hx
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    ((hb hf hv).trans_lt (ENNReal.mul_lt_top hc hf.1.eLpNorm_lt_top))

end Operators

variable {q : ℕ → Field} {U : ℕ → Flow} {D : ℕ → Stress}

/-- One error sequence works for every lag in the closed interval. -/
theorem uniform_errors (A : Operators K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hd : DualMild.Density (exterior K a))
    (hf : Datum (exterior K a) f) (hv : Orbit K T a h r f v G)
    (hq : ∀ n, Datum (exterior K a) (q n)) (hU : ∀ n, Orbit K T a h r (q n) (U n) (D n))
    (hl : Tendsto (fun n => eLpNorm (q n - f) 2 (dx (exterior K a))) atTop (𝓝 0))
    (hk : 0 < k) :
    ∃ d : ℕ → ℝ≥0∞, Tendsto d atTop (𝓝 0) ∧ ∀ n, ∀ s ∈ Icc 0 k,
      eLpNorm (U n s - v s) 2 (dx (exterior K a)) ≤ d n := by
  obtain ⟨C,hC,h1,hb⟩ := A.uniform ha hh r hk
  have ht := ENNReal.Tendsto.const_mul hl (Or.inr hC.ne)
  rw [mul_zero] at ht
  refine ⟨_,ht,fun n s hs => ?_⟩
  rcases hs.1.eq_or_lt with h0|h0
  · subst s
    rw [eLpNorm_congr_ae ((hU n).initial.sub hv.initial)]
    exact le_mul_of_one_le_left bot_le h1
  have he := (A.sub ha hh hd (hq n) hf (hU n) hv).velocity s h0
  simp only [Pi.sub_apply] at he
  rw [eLpNorm_congr_ae he]
  exact hb _ (datum_sub (hq n) hf) s ⟨h0,hs.2⟩

theorem gradient_limit (A : Operators K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hd : DualMild.Density (exterior K a))
    (hf : Datum (exterior K a) f) (hv : Orbit K T a h r f v G)
    (hq : ∀ n, Datum (exterior K a) (q n)) (hU : ∀ n, Orbit K T a h r (q n) (U n) (D n))
    (hl : Tendsto (fun n => eLpNorm (q n - f) 2 (dx (exterior K a))) atTop (𝓝 0))
    (hx : 0 < x) :
    Tendsto (fun n => eLpNorm (D n x - G x) 2 (dx (exterior K a))) atTop (𝓝 0) := by
  obtain ⟨_,hc,hb⟩ := A.gradient_bound ha hh r hx
  have ht := ENNReal.Tendsto.const_mul hl (Or.inr hc.ne)
  rw [mul_zero] at ht
  exact tendsto_const_nhds.squeeze ht (fun _ => bot_le) fun n =>
    hb (datum_sub (hq n) hf) (A.sub ha hh hd (hq n) hf (hU n) hv)

/-- Uniform velocity convergence transfers weak continuity through lag zero. -/
theorem weak_limit (had : ∀ n, Admissible Ω k (U n) (D n))
    (hv : ∀ s ∈ Icc 0 k, MemLp (v s) 2 (dx Ω))
    {d : ℕ → ℝ≥0∞} (hl : Tendsto d atTop (𝓝 0))
    (hd : ∀ n, ∀ s ∈ Icc 0 k, eLpNorm (U n s - v s) 2 (dx Ω) ≤ d n)
    (hg : MemLp g 2 (dx Ω)) : ContinuousOn (fun s => pairing Ω (v s) g) (Icc 0 k) := by
  have hu : TendstoUniformlyOn (fun n s => pairing Ω (U n s) g)
      (fun s => pairing Ω (v s) g) atTop (Icc 0 k) := by
    apply EMetric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have he := ENNReal.Tendsto.mul_const hl (Or.inr hg.eLpNorm_ne_top)
    rw [zero_mul] at he
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn s hs
    rw [edist_comm, eDist_eq_eNorm_sub, ← pairing_sub ((had n).mem hs) (hv s hs) hg]
    have hb := Window.pairing_le (Ω := Ω) (f := U n s - v s) (g := g)
      (show Real.HolderConjugate 2 2 by constructor <;> norm_num)
      (by simpa using ((had n).mem hs).sub (hv s hs)) (by simpa using hg.eLpNorm_lt_top)
    norm_num only [ENNReal.ofReal_ofNat] at hb
    exact (hb.trans (mul_le_mul_left (hd n s hs) _)).trans_lt hn
  exact hu.continuousOn (Eventually.frequently (Eventually.of_forall fun n => (had n).weak g hg))

end Finn.VolterraJoint
