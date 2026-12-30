-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.VolterraJointRegular
public import Finn.GraphVelocity
public import Finn.DuhamelTrace
public import Finn.DuhamelForwardStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesOrbit

open EnergyTest VolterraJoint
open AnnulusBuild (zero_speed)

/-! Regularity of the zero-drift orbit of a compact solenoidal test.
The joint Volterra representative supplies the slices, including time zero.
The strong derivative trace controls the part of the time integral where
the squared diagonal gradient estimate alone would be singular. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a k : ℝ} {g : Field} {v : Flow} {G : Stress}

private theorem pairing_dist {u w f : Field} (hu : MemLp u 2 (dx Ω))
    (hw : MemLp w 2 (dx Ω)) (hf : MemLp f 2 (dx Ω)) :
    edist (pairing Ω u f) (pairing Ω w f) ≤
      eLpNorm (u-w) 2 (dx Ω) * eLpNorm f 2 (dx Ω) := by
  rw [eDist_eq_eNorm_sub, ← pairing_sub hu hw hf]
  simpa only [ENNReal.ofReal_ofNat] using
    (Window.pairing_le Real.HolderConjugate.two_two (Ω := Ω) (f := u-w) (g := f)
      (by simpa using hu.sub hw) (by simpa using hf.eLpNorm_lt_top))

/-- The orthogonal projection of an arbitrary test can be approximated
once for the entire orbit. The uniform velocity bound makes the resulting
scalar convergence uniform on the closed time interval. -/
private theorem weak_of_probes (hd : DualMild.Density Ω)
    (hv : ∀ s ∈ Icc 0 k, Datum Ω (v s))
    (hb : (⨆ s ∈ Icc 0 k, eLpNorm (v s) 2 (dx Ω)) < ⊤)
    (hc : ∀ q, DualMild.Probe Ω q → ContinuousOn (fun s => pairing Ω (v s) q) (Icc 0 k))
    (f : Field) (hf : MemLp f 2 (dx Ω)) :
    ContinuousOn (fun s => pairing Ω (v s) f) (Icc 0 k) := by
  obtain ⟨w,hw,_,hp⟩ := projection hd hf
  obtain ⟨q,hq,hl⟩ := hd w hw
  have hu : TendstoUniformlyOn (fun n s => pairing Ω (v s) (q n))
      (fun s => pairing Ω (v s) f) atTop (Icc 0 k) := by
    apply EMetric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have he := ENNReal.Tendsto.mul_const hl (Or.inr hb.ne)
    rw [zero_mul] at he
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn s hs
    rw [edist_comm, DualMild.pairing_comm Ω (v s) f, ← hp _ (hv s hs),
      DualMild.pairing_comm Ω (v s) (q n)]
    refine (pairing_dist (DualMild.smooth_mem (hq n).1) hw.1 (hv s hs).1).trans_lt ?_
    exact lt_of_le_of_lt (mul_le_mul_right
      (le_biSup (fun t => eLpNorm (v t) 2 (dx Ω)) hs) _) hn
  exact hu.continuousOn (Eventually.frequently (Eventually.of_forall fun n => hc _ (hq n)))

private theorem probe_continuous (A : Operators K T P)
    (hvel : DuhamelTrace.StokesVelocity K T) (hs : DuhamelForward.StokesLaws K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hg : DualMild.Probe (exterior K a) g)
    (hv : Orbit K T a 0 0 g v G) (q : Field) (hq : DualMild.Probe (exterior K a) q) :
    ContinuousOn (fun s => pairing (exterior K a) (v s) q) (Icc 0 k) := by
  have hg' := Geometry.datum_of_smoothTest hg.1 hg.2
  have he (t : ℝ) (ht : 0 < t) :
      v t =ᵐ[dx (exterior K a)] T.forward a 0 t 0 g := by simpa using hv.velocity t ht
  intro s hs'
  rcases hs'.1.eq_or_lt with h0|h0
  · subst s
    apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    have hm := DualMild.smooth_mem hq.1
    have hl := ENNReal.Tendsto.mul_const (hvel a ha g hg.1 hg.2) (Or.inr hm.eLpNorm_ne_top)
    rw [zero_mul] at hl
    apply EMetric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, hl.eventually (gt_mem_nhds hε)] with t ht ht'
    rw [DualMild.pairing_congr (he t ht) EventuallyEq.rfl,
      DualMild.pairing_congr hv.initial EventuallyEq.rfl]
    exact (pairing_dist (DualMild.forward_datum A.window A.compose ha zero_speed ht hg').1
      hg'.1 hm).trans_lt ht'
  · have hV := (hs.velocity a ha g (DuhamelForward.test_mem hg.1 4) hg'.2).1
    apply ContinuousAt.continuousWithinAt
    refine (hV s h0 q hq.1 hq.2).continuousAt.congr ?_
    filter_upwards [lt_mem_nhds h0] with t ht
    exact DualMild.pairing_congr (he t ht).symm EventuallyEq.rfl

private theorem initial_bound (hgrad : DuhamelTrace.StokesGradient K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hg : DualMild.Probe (exterior K a) g) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      tensorNorm (exterior K a) (grad (T.forward a 0 t 0 g)) 2 ≤ M := by
  let Ω := exterior K a
  let B (i : Fin 2) := 1 + eLpNorm (Dx i g) 2 (dx Ω)
  have hfin (i : Fin 2) : B i < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      (DualMild.smooth_mem (Tested.smooth_Dx hg.1 i)).eLpNorm_lt_top⟩
  have hcol (i : Fin 2) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      eLpNorm (Dx i (T.forward a 0 t 0 g)) 2 (dx Ω) ≤ B i := by
    filter_upwards [(hgrad a ha g hg.1 hg.2 i).eventually (gt_mem_nhds zero_lt_one)] with t ht
    simpa only [sub_add_cancel] using
      (eLpNorm_add_le (μ := dx Ω) (f := Dx i (T.forward a 0 t 0 g) - Dx i g) (g := Dx i g)
        (one_le_two : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add (le_of_lt ht) le_rfl)
  refine ⟨B 0 + B 1, ENNReal.add_lt_top.mpr ⟨hfin 0,hfin 1⟩, ?_⟩
  filter_upwards [hcol 0,hcol 1] with t h₀ h₁
  exact (Window.grad_norm_le _ _ one_le_two).trans (add_le_add h₀ h₁)

/-- No estimate at the single time zero is required for the gradient.
The bound on positive lags may depend on the test and on the window. -/
private theorem gradient_uniform (A : Operators K T P) (hgrad : DuhamelTrace.StokesGradient K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hg : DualMild.Probe (exterior K a) g)
    (hv : Orbit K T a 0 0 g v G) (hk : 0 < k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Ioc 0 k, eLpNorm (G t) 2 (dx (exterior K a)) ≤ C := by
  let Ω := exterior K a
  obtain ⟨M,hM,hnear⟩ := initial_bound hgrad ha hg
  obtain ⟨δ,hδ,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hd := Geometry.datum_of_smoothTest hg.1 hg.2
  have hlow := Window.duhamelLow A.stokes A.helmholtz A.compose A.weighted A.formulas
  obtain ⟨L,hL,hb⟩ := Window.diagonal_gradient A.weighted hlow false hk
    (by norm_num : (1:ℝ) < 2) le_rfl
  let N := ENNReal.ofReal (L * δ ^ (-(1/2:ℝ))) * eLpNorm g 2 (dx Ω)
  have hN : N < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.1.eLpNorm_lt_top
  refine ⟨max M N, max_lt hM hN, fun t ht => ?_⟩
  have he : G t =ᵐ[dx Ω] grad (T.forward a 0 t 0 g) := by simpa using hv.gradient t ht.1
  rw [eLpNorm_congr_ae he]
  refine le_trans (b := tensorNorm Ω (grad (T.forward a 0 t 0 g)) 2) ?_ ?_
  · have hm : Measurable (grad (T.forward a 0 t 0 g)) :=
      Measurable.of_eval fun i => measurable_fderiv_apply_const ℝ _ (axis i)
    apply eLpNorm_mono hm.aestronglyMeasurable
    intro y
    rw [Real.norm_of_nonneg (show 0 ≤ matrixSize _ from Real.sqrt_nonneg _)]
    exact Extension.norm_le_matrixSize _
  rcases lt_or_ge t δ with h|h
  · exact le_max_of_le_left (hsmall ⟨ht.1,h⟩)
  have hlarge := hb a ha 0 zero_speed 0 g (by simpa [Window.velocity,Datum] using hd) t ht
  simp only [Window.output, Window.flow, Bool.false_eq_true, ↓reduceIte,
    ENNReal.ofReal_ofNat,zero_add] at hlarge
  exact le_max_of_le_right (hlarge.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ h (by norm_num)) hL.le)) _))

private theorem gradient_mem (hm : Measurable (Function.uncurry G))
    (hb : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Ioc 0 k, eLpNorm (G t) 2 (dx Ω) ≤ C) :
    MemLp (Function.uncurry G) 2 (cylinder Ω k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  obtain ⟨C,hC,hbound⟩ := hb
  apply LiftMild.mem_mass hm
  rw [LiftMild.mass_prod hm]
  refine lt_of_le_of_lt (b := ∫⁻ _ in Ioo (0:ℝ) k, C ^ 2) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← LiftMild.sq_norm hm.of_uncurry_left.aestronglyMeasurable]
    exact pow_le_pow_left₀ bot_le (hbound s ⟨hs.1,hs.2.le⟩) 2
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hC) (by simp [Real.volume_Ioo])

private theorem trace_congr {f : Field} {D H : Force} (ht : ZeroTrace Ω g D)
    (hf : f =ᵐ[dx Ω] g) (hH : H =ᵐ[dx Ω] D) : ZeroTrace Ω f H := by
  obtain ⟨hg,hD,q,hq,hv,hG⟩ := ht
  refine ⟨hg.ae_eq hf.symm,hD.ae_eq hH.symm,q,hq,hv.congr fun n => ?_,hG.congr fun n => ?_⟩
  · exact eLpNorm_congr_ae ((EventuallyEq.rfl (f := q n)).sub hf.symm)
  · exact eLpNorm_congr_ae ((EventuallyEq.rfl (f := grad (q n))).sub hH.symm)

/-- Admissible projected Stokes orbits on every finite window. The
velocity agrees with the projected response at every positive time,
including times outside the chosen window. -/
theorem regular (A : VolterraJoint.Operators K T P)
    (hvel : DuhamelTrace.StokesVelocity K T) (hgrad : DuhamelTrace.StokesGradient K T)
    (hs : DuhamelForward.StokesLaws K T)
    (ht : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ g, DualMild.Probe (exterior K a) g → ∀ s > 0,
      ZeroTrace (exterior K a) (T.forward a 0 s 0 g) (grad (T.forward a 0 s 0 g))) :
    DualMild.StokesRegular K T := by
  intro a ha g hg k hk
  have hd := GraphApprox.velocity A.body ha.1
  have hf := Geometry.datum_of_smoothTest hg.1 hg.2
  obtain ⟨V,D,_,_,horb⟩ := A.orbits ha zero_speed hf
  have hv := horb 0
  have he (s : ℝ) (hs' : 0 < s) :
      V 0 s =ᵐ[dx (exterior K a)] T.forward a 0 s 0 g := by simpa using hv.velocity s hs'
  have hdata (s : ℝ) (hs' : s ∈ Icc 0 k) : Datum (exterior K a) (V 0 s) := by
    rcases hs'.1.eq_or_lt with h0|h0
    · subst s
      exact DualMild.datum_congr hf hv.initial.symm
    exact DualMild.datum_congr (DualMild.forward_datum A.window A.compose ha zero_speed h0 hf)
      (he s h0).symm
  have hb := A.bound ha zero_speed hf hv hk
  refine ⟨V 0,D 0,⟨hv.meas.aestronglyMeasurable,hb,
    gradient_mem hv.gradMeas (gradient_uniform A hgrad ha hg hv hk),?_,
    fun s h => (hdata s h).2,weak_of_probes hd hdata hb (probe_continuous A hvel hs ha hg hv)⟩,
    fun r hr => (he r hr).trans (projected_eq A ha hd zero_speed hr hf.1 hf (fun _ _ => rfl))⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs'
  exact trace_congr (ht a ha g hg s hs'.1) (he s hs'.1) (by simpa using hv.gradient s hs'.1)

end Finn.StokesOrbit
