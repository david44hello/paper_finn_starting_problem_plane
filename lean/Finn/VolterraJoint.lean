-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.VolterraLow
public import Finn.LiftMildKernel
public import Finn.ReverseFlowVersion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraJoint

open Window VolterraSpace

/-! The starting time enters the low Volterra series through the translated
scalar drift. Work in the fixed spatial L^q space until after summation,
so the choice of spatial representatives preserves every pair of times. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q : ℝ} {h : Speed} {f : Field}

section Series

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)

/-- Strong measurability of every fixed-vector orbit suffices for
evaluation on a varying strongly measurable vector. -/
private theorem eval {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : α → E →L[ℝ] E} {v : α → E}
    (hA : ∀ z, StronglyMeasurable (fun p => A p z)) (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun p => A p (v p)) := by
  induction v, hv using StronglyMeasurable.induction with
  | @ind z s hs =>
    convert (hA z).indicator hs using 1
    funext p
    by_cases hp : p ∈ s <;> simp [hp]
  | add _ _ _ _ hu hw =>
    simp only [Pi.add_apply, map_add]
    exact hu.add hw
  | lim _ _ hm ht =>
    refine stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.mpr fun p => ?_)
    exact ((A p).continuous.tendsto _).comp (ht p)

def drift (b : Bool) (h : Speed) (r u : ℝ) : ℝ := signedSpeed b h (r+u)

private theorem step (hh : MeasurableSpeed h) (b j : Bool) (i : Fin 2)
    {Y : ℝ × ℝ → X (exterior K a) q} (hY : StronglyMeasurable Y) :
    StronglyMeasurable (fun p : ℝ × ℝ =>
      ∫ u in Ioo 0 p.2, D.kernel (drift b h p.1) j i p.2 u (Y (p.1,u))) := by
  have hd : Measurable (fun p : (ℝ × ℝ) × ℝ => drift b h p.1.1 p.2) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1 + p.2) :=
      measurable_fst.fst.add measurable_snd
    cases b
    · exact (hh.1.comp hm).neg
    · exact hh.1.comp hm.neg
  have hk : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
      D.kernel (drift b h p.1.1) j i p.1.2 p.2 (Y (p.1.1,p.2))) := by
    refine eval (A := fun p : (ℝ × ℝ) × ℝ =>
      D.kernel (drift b h p.1.1) j i p.1.2 p.2) ?_
      (hY.comp_measurable (measurable_fst.fst.prodMk measurable_snd))
    intro z
    have hz := D.orbit j i _ (projection_good D.helmholtz D.lower D.scale z)
    exact hd.stronglyMeasurable.smul
      (hz.comp_measurable (measurable_fst.snd.sub measurable_snd))
  let S := {p : (ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 < p.1.2}
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd)
  convert (hk.indicator hs).integral_prod_right' (ν := volume) using 1
  funext p
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  by_cases hu : u ∈ Ioo 0 p.2
  · rw [indicator_of_mem hu, indicator_of_mem (show (p,u) ∈ S from hu)]
  · rw [indicator_of_notMem hu, indicator_of_notMem (show (p,u) ∉ S from hu)]

theorem solution_meas (hh : MeasurableSpeed h) (hf : Good (exterior K a) q f)
    (b : Bool) :
    StronglyMeasurable (fun p : ℝ × ℝ => D.solution (drift b h p.1) f p.2) := by
  unfold Inputs.solution VolterraSolve.series
  apply StronglyMeasurable.tsum
  intro n
  induction n with
  | zero => exact (D.orbit true 0 f hf).comp_measurable measurable_snd
  | succ n ih =>
    simp only [VolterraSolve.term]
    exact step D hh b true 0 (Y := fun p =>
      VolterraSolve.term (D.kernel (drift b h p.1) true 0) (free K T a q true 0 f) n p.2) ih

/-- Velocity and each derivative, jointly in the initial time and lag.
The flag b covers both the forward and reflected adjoint clocks. -/
theorem reconstruct_meas (hh : MeasurableSpeed h) (hf : Good (exterior K a) q f)
    (b j : Bool) (i : Fin 2) :
    StronglyMeasurable (fun p : ℝ × ℝ =>
      D.reconstruct (drift b h p.1) f (D.solution (drift b h p.1) f) j i p.2) :=
  ((D.orbit j i f hf).comp_measurable measurable_snd).add
    (step D hh b j i (Y := fun p => D.solution (drift b h p.1) f p.2) (solution_meas D hh hf b))

end Series

/-- The ball-average version for a real parameter also works for a
standard Borel parameter. Reindex by a measurable embedding with a
measurable left inverse. This step uses no measure on the parameter. -/
theorem version_meas {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    (ho : MeasurableSet Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 2)
    {U : α → Lp Vec p (dx Ω)} (hU : StronglyMeasurable U) :
    Measurable (fun z : α × Plane => ReverseFlow.version Ω (U z.1) z.2) := by
  subst p
  have he := measurableEmbedding_embeddingReal α
  let W : Flow := fun r => U (he.invFun r)
  have hm (g : Field) (hg : MemLp g 2 (dx Ω)) :
      Measurable (fun r => pairing Ω g (W r)) := by
    have hc : Continuous (fun u : Lp Vec 2 (dx Ω) => inner ℝ (hg.toLp g) u) :=
      continuous_const.inner continuous_id
    have eq (r : ℝ) : pairing Ω g (W r) = inner ℝ (hg.toLp g) (U (he.invFun r)) := by
      rw [pairing, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with y hy
      rw [hy]
    simp_rw [eq]
    exact (hc.comp_stronglyMeasurable (hU.comp_measurable he.measurable_invFun)).measurable
  have hv := ReverseFlow.version_meas ho (v := W) (fun _ => Lp.memLp _) hm
  have H := hv.comp (f := fun z : α × Plane => (embeddingReal α z.1, z.2))
    ((he.measurable.comp measurable_fst).prodMk measurable_snd)
  simpa only [Function.comp_def, W, he.leftInverse_invFun _] using H

open VolterraBridge

private theorem insert_initial {u : (ℝ × ℝ) × Plane → Vec} (hu : Measurable u)
    {w : Field} (hw : Measurable w) :
    Measurable (fun z : ℝ × ℝ × Plane =>
      if 0 < z.2.1 then u ((z.1,z.2.1),z.2.2) else if z.2.1 = 0 then w z.2.2 else 0) := by
  have hpair : Measurable (fun z : ℝ × ℝ × Plane => ((z.1,z.2.1),z.2.2)) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hpos := hu.comp hpair
  have hzero : Measurable (fun z : ℝ × ℝ × Plane => if z.2.1 = 0 then w z.2.2 else 0) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
      (hw.comp measurable_snd.snd) measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst) hpos hzero

/-- Pick a representative of one component, with a separately specified
measurable value at lag zero and zero values at negative lags. -/
private theorem component_rep (hK : Body K) (hi : Interior K T) (hr : LowRep K T P)
    [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q) (hq : ENNReal.ofReal q = 2)
    (hh : MeasurableSpeed h) (hf : Good (exterior K a) q f)
    (j : Bool) (i : Fin 2) {w : Field} (hw : Measurable w) :
    ∃ U : ℝ → Flow, Measurable (Function.uncurry (LiftMild.row U)) ∧
      ∀ r, U r 0 = w ∧ ∀ x > 0, U r x =ᵐ[dx (exterior K a)]
        component j i (T.forward a h (x+r) r f) := by
  let Ω := exterior K a
  have ho := (open_domain hK a).measurableSet
  let F : ℝ × ℝ → X Ω q := fun p =>
    D.reconstruct (drift false h p.1) f (D.solution (drift false h p.1) f) j i p.2
  have hm := version_meas ho hq (U := F) (reconstruct_meas D hh hf false j i)
  let U : ℝ → Flow := fun r x y =>
    if 0 < x then ReverseFlow.version Ω (F (r,x)) y else if x = 0 then w y else 0
  refine ⟨U, ?_, fun r => ⟨by funext y; simp [U], ?_⟩⟩
  · have hinit := insert_initial hm hw
    exact hinit
  · intro x hx
    have hF : MemLp (⇑(F (r,x))) 2 (dx Ω) := by
      convert Lp.memLp (F (r,x)) using 1
      exact hq.symm
    have he : U r x = ReverseFlow.version Ω (F (r,x)) := by
      funext y
      simp only [U, ite_eq_left hx]
    rw [he, add_comm x r]
    exact (ReverseFlow.version_ae ho hF).trans
      (component_eq hK hi hr D hh false r hx hf j i).symm

/-- Use any prescribed measurable initial field at lag zero. The velocity
and gradient identifications hold in space at every positive lag, for
every starting time. -/
theorem forward_with_initial (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hf : Datum (exterior K a) f)
    {w : Field} (hw : Measurable w) :
    ∃ (V : ℝ → Flow) (G : ℝ → Stress),
      Measurable (Function.uncurry (LiftMild.row V)) ∧
      (∀ i, Measurable (Function.uncurry (LiftMild.row (LiftMild.column G i)))) ∧
      ∀ r, V r 0 = w ∧ ∀ x > 0,
        V r x =ᵐ[dx (exterior K a)] T.forward a h (x+r) r f ∧
        G r x =ᵐ[dx (exterior K a)] grad (T.forward a h (x+r) r f) := by
  have hq : (1:ℝ) < 2 := by norm_num
  let := exponent_fact hq
  have D := L.inputs hs hp ha hq le_rfl
  have hg : Good (exterior K a) 2 f := by
    simpa only [Good, Datum, ENNReal.ofReal_ofNat] using hf
  have rep := component_rep hK hi hr D (by norm_num) hh hg
  obtain ⟨V,hV,hv⟩ := rep false 0 hw
  choose W hW hw' using fun i => rep true i (w := 0) measurable_const
  let G : ℝ → Stress := fun r x y i => W i r x y
  refine ⟨V,G,hV,hW,fun r => ⟨(hv r).1,fun x hx => ⟨(hv r).2 x hx,?_⟩⟩⟩
  filter_upwards [ae_all_iff.mpr fun i => (hw' i r).2 x hx] with y hy
  exact funext hy

/-- Joint representatives for the L² forward evolution of a solenoidal
datum. Only measurability and the speed bound are used for h. -/
theorem forward (hK : Body K) (hs : Stokes K T) (hp : Helmholtz K P)
    (L : LowStokes K T P) (hi : Interior K T) (hr : LowRep K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h) (hf : Datum (exterior K a) f) :
    ∃ (V : ℝ → Flow) (G : ℝ → Stress),
      Measurable (Function.uncurry (LiftMild.row V)) ∧
      (∀ i, Measurable (Function.uncurry (LiftMild.row (LiftMild.column G i)))) ∧
      ∀ r, V r 0 =ᵐ[dx (exterior K a)] f ∧ ∀ x > 0,
        V r x =ᵐ[dx (exterior K a)] T.forward a h (x+r) r f ∧
        G r x =ᵐ[dx (exterior K a)] grad (T.forward a h (x+r) r f) := by
  have hm := hf.1.aestronglyMeasurable
  obtain ⟨V,G,hV,hG,hvg⟩ :=
    forward_with_initial hK hs hp L hi hr ha hh hf hm.stronglyMeasurable_mk.measurable
  exact ⟨V,G,hV,hG,fun r => ⟨(hvg r).1.symm ▸ hm.ae_eq_mk.symm, (hvg r).2⟩⟩

end Finn.VolterraJoint
