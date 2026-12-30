-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ClassicalData
public import Finn.StokesConsequences

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesReciprocity

open AnnulusBuild (two two_inner two_dist)
open DualMild (Probe smooth_mem pairing_comm)

/-! Reciprocity for smooth data at zero drift. The compact test equation
extends to zero-trace solenoidal velocities by graph density. Its two
applications give equal partial derivatives of the two-time pairing. -/

variable {Ω K : Set Plane} {u v : Field} {U V : Flow} {s t a : ℝ}

private def form (Ω : Set Plane) (u v : Field) : ℝ :=
  -(∑ i, inner ℝ (two Ω (Dx i u)) (two Ω (Dx i v)))

private theorem form_comm (Ω : Set Plane) (u v : Field) : form Ω u v = form Ω v u := by
  unfold form
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => real_inner_comm _ _)

private theorem form_lap (hu : ZeroTrace Ω u (grad u)) (hv : SmoothTest Ω v) :
    pairing Ω u (lap v) = form Ω u v := by
  have hm (i : Fin 2) : MemLp (Dx i u) 2 (dx Ω) := hu.2.1.eval i
  have he (i : Fin 2) : inner ℝ (two Ω (Dx i u)) (two Ω (Dx i v)) =
      -pairing Ω u (Dx i (Dx i v)) := by
    rw [two_inner (hm i) (smooth_mem (Tested.smooth_Dx hv i))]
    exact DualMild.parts hu (Tested.smooth_Dx hv i) i
  have hi (i : Fin 2) := EnergyTest.inner_integrable hu.1
    (smooth_mem (Tested.smooth_Dx (Tested.smooth_Dx hv i) i))
  simp only [form, he, Fin.sum_univ_two, MildWeak.lap_sum, pairing, Pi.add_apply,
    inner_add_right, integral_add (hi 0) (hi 1), neg_add, neg_neg]

private theorem two_limit {ι : Type} {l : Filter ι} {f : ι → Field}
    (hm : ∀ᶠ n in l, MemLp (f n) 2 (dx Ω)) (hu : MemLp u 2 (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (f n - u) 2 (dx Ω)) l (𝓝 0)) :
    Tendsto (fun n => two Ω (f n)) l (𝓝 (two Ω u)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  rw [ENNReal.toReal_zero] at h
  exact h.congr' (hm.mono fun n hn => (two_dist hn hu).symm)

private theorem column_limit {f : ℕ → Field} (hf : ∀ n, SmoothTest Ω (f n))
    (hv : ZeroTrace Ω v (grad v))
    (hl : Tendsto (fun n => eLpNorm (grad (f n) - grad v) 2 (dx Ω)) atTop (𝓝 0))
    (i : Fin 2) :
    Tendsto (fun n => two Ω (Dx i (f n))) atTop (𝓝 (two Ω (Dx i v))) := by
  have hm (n) := smooth_mem (Tested.smooth_Dx (hf n) i)
  have hd : MemLp (Dx i v) 2 (dx Ω) := hv.2.1.eval i
  apply two_limit (Eventually.of_forall hm) hd
  refine tendsto_const_nhds.squeeze hl (fun _ => bot_le) fun n => ?_
  exact eLpNorm_mono ((hm n).sub hd).aestronglyMeasurable
    (fun y => norm_le_pi_norm ((grad (f n) - grad v) y) i)

/-- The tested equation at a fixed spatial velocity in the solenoidal
Dirichlet form domain. Gradient continuity makes the differentiated
pairings converge uniformly in a neighborhood of each positive time. -/
private theorem tested (hd : EnergyVariational.GraphDensity Ω)
    (he : MildWeak.Equation Ω 0 0 U)
    (hz : ∀ r > 0, ZeroTrace Ω (U r) (grad (U r)))
    (ht : 0 < t)
    (hc : ∀ i, ContinuousAt (fun r => two Ω (Dx i (U r))) t)
    (hv : ZeroTrace Ω v (grad v)) (hs : Solenoidal Ω v) :
    HasDerivAt (fun r => pairing Ω (U r) v) (form Ω (U t) v) t := by
  obtain ⟨f,hf,hl,hg⟩ := hd v _ hv hs
  let F := fun n r => pairing Ω (U r) (f n)
  let G := fun n r => form Ω (U r) (f n)
  let g := fun r => form Ω (U r) v
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f := F) (f' := G) (g' := g)
    (l := atTop) ?_ ?_ ?_
  · have hi (i : Fin 2) := column_limit (fun n => (hf n).1) hv hg i
    have h₁ : Tendsto (fun p : ℕ × ℝ => G p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t)) := by
      exact Tendsto.neg (tendsto_finsetSum _ fun i _ =>
        ((hc i).tendsto.comp tendsto_snd).inner (𝕜 := ℝ) ((hi i).comp tendsto_fst))
    have h₂ : Tendsto (fun p : ℕ × ℝ => g p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t)) := by
      exact Tendsto.neg (tendsto_finsetSum _ fun i _ =>
        ((hc i).tendsto.comp tendsto_snd).inner (𝕜 := ℝ) tendsto_const_nhds)
    have h := h₂.dist h₁
    rw [dist_self] at h
    exact Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => h.eventually (gt_mem_nhds hε)
  · filter_upwards [tendsto_snd.eventually (lt_mem_nhds ht)] with p hp
    have h := he p.2 hp (f p.1) (hf p.1).1 (hf p.1).2
    simpa only [Pi.zero_apply, zero_mul, add_zero, form_lap (hz _ hp) (hf p.1).1] using h
  · filter_upwards [lt_mem_nhds ht] with r hr
    have h := DualMild.pairing_limit (fun n => smooth_mem (hf n).1) hv.1 (hz r hr).1 hl
    simpa only [pairing_comm Ω _ (U r)] using h

open ContinuousLinearMap in
/-- If both continuous partial derivatives are the same, the pairing
is constant along every segment on which the sum of times is fixed. -/
private theorem diagonal {F G : ℝ → ℝ → ℝ}
    (hx : ∀ x > 0, ∀ y > 0, HasDerivAt (fun r => F r y) (G x y) x)
    (hy : ∀ x > 0, ∀ y > 0, HasDerivAt (F x) (G x y) y)
    (hc : ∀ x > 0, ∀ y > 0, ContinuousAt (Function.uncurry G) (x,y))
    (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => F r (t-r)) 0 s := by
  let L := fun x y => toSpanSingleton ℝ (G x y)
  have ht := sub_pos.mpr hs.2
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t-s), 0 < p.1 ∧ 0 < p.2 :=
    (continuousAt_fst.eventually (lt_mem_nhds hs.1)).and
      (continuousAt_snd.eventually (lt_mem_nhds ht))
  have hL : ContinuousAt (Function.uncurry L) (s,t-s) :=
    (toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp (hc _ hs.1 _ ht)
  have h := hasStrictFDerivAt_uncurry_coprod (f := F) (f₁ := L) (f₂ := L)
    (hpos.mono fun p hp => (hx _ hp.1 _ hp.2).hasFDerivAt)
    (hpos.mono fun p hp => (hy _ hp.1 _ hp.2).hasFDerivAt) hL hL
  have hd := (hasDerivAt_id' s).prodMk ((hasDerivAt_id' s).const_sub t)
  simpa [Function.comp_def, Function.uncurry, L] using! h.hasFDerivAt.comp_hasDerivAt s hd

private structure Regular (Ω : Set Plane) (U : Flow) (u : Field) : Prop where
  mem : MemLp u 2 (dx Ω)
  sol : ∀ r > 0, Solenoidal Ω (U r)
  trace : ∀ r > 0, ZeroTrace Ω (U r) (grad (U r))
  eqn : MildWeak.Equation Ω 0 0 U
  initial : Tendsto (fun r => two Ω (U r)) (𝓝[>] 0) (𝓝 (two Ω u))
  vel : ∀ r > 0, ContinuousAt (fun x => two Ω (U x)) r
  grad_cont : ∀ r > 0, ∀ i, ContinuousAt (fun x => two Ω (Dx i (U x))) r

private theorem moving (hd : EnergyVariational.GraphDensity Ω)
    (hu : Regular Ω U u) (hv : Regular Ω V v) (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r => pairing Ω (U r) (V (t-r))) 0 s := by
  refine diagonal (F := fun x y => pairing Ω (U x) (V y))
    (G := fun x y => form Ω (U x) (V y)) ?_ ?_ ?_ hs
  · intro x hx y hy
    exact tested hd hu.eqn hu.trace hx (hu.grad_cont x hx) (hv.trace y hy) (hv.sol y hy)
  · intro x hx y hy
    simp_rw [pairing_comm Ω (U x), form_comm Ω (U x)]
    exact tested hd hv.eqn hv.trace hy (hv.grad_cont y hy) (hu.trace x hx) (hu.sol x hx)
  · intro x hx y hy
    exact Tendsto.neg (tendsto_finsetSum _ fun i _ =>
      ((hu.grad_cont x hx i).tendsto.comp continuousAt_fst.tendsto).inner (𝕜 := ℝ)
        ((hv.grad_cont y hy i).tendsto.comp continuousAt_snd.tendsto))

private theorem endpoints (hd : EnergyVariational.GraphDensity Ω)
    (hu : Regular Ω U u) (hv : Regular Ω V v) (ht : 0 < t) :
    pairing Ω (U t) v = pairing Ω u (V t) := by
  let P := fun r => pairing Ω (U r) (V (t-r))
  have hP (r) (hr : r ∈ Ioo 0 t) : HasDerivAt P 0 r := moving hd hu hv hr
  have he : ∀ r ∈ Ioo 0 t, P (t-r) = P r := by
    intro r hr
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hP x hx).deriv) ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩ hr
  have hsub : Tendsto (fun r => t-r) (𝓝[>] 0) (𝓝 t) := by
    simpa only [sub_zero] using
      (show Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_sub t
  have h₁ := ((hu.vel t ht).tendsto.comp hsub).inner (𝕜 := ℝ) hv.initial
  have h₂ := hu.initial.inner (𝕜 := ℝ) ((hv.vel t ht).tendsto.comp hsub)
  rw [← two_inner (hu.trace t ht).1 hv.mem, ← two_inner hu.mem (hv.trace t ht).1]
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with r hr hr'
  have hp := sub_pos.mpr (show r < t from hr')
  dsimp only [Function.comp_apply]
  rw [two_inner (hu.trace _ hp).1 (hv.trace _ hr).1,
    two_inner (hu.trace _ hr).1 (hv.trace _ hp).1]
  simpa only [P, sub_sub_cancel] using he r ⟨hr,hr'⟩

open VolterraSpace
variable {T : Evolution} {P : Window.Projection} {q : ℝ}

/-- Compare the two lags by applying the same bounded operator at
the smaller lag to the initial datum and its short-time evolution.
This works for each spatial derivative as well as for the velocity. -/
private theorem free_cont [Fact (1 ≤ ENNReal.ofReal q)]
    (A : Inputs K T P a q) (L : VolterraRestart.Laws K T P a q)
    (hu : Good (exterior K a) q u)
    (hc : Tendsto (fun r => eLpNorm (T.forward a 0 r 0 u - u) (ENNReal.ofReal q)
      (dx (exterior K a))) (𝓝[>] 0) (𝓝 0))
    (j : Bool) (i : Fin 2) (ht : 0 < t) :
    ContinuousAt (free K T a q j i u) t := by
  let f := free K T a q false 0 u
  let g := free K T a q j i u
  let w := hu.1.toLp u
  have h₀ : Tendsto f (𝓝[>] 0) (𝓝 w) := by
    refine Lp.tendsto_Lp_of_tendsto_eLpNorm u hu.1 (hc.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have he := free_ae A.stokes A.lower A.upper A.scale hu hr false 0
    exact eLpNorm_congr_ae (he.symm.sub EventuallyEq.rfl)
  obtain ⟨C,_,hb⟩ := A.op_bound j
  have hdist (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
      dist (g y) (g x) ≤ C * x ^ (-Window.loss j) * dist (f (y-x)) w := by
    have he : A.op j i x (f (y-x)) = g y := by
      simpa only [sub_add_cancel] using
        VolterraRestart.op_free A L (sub_pos.mpr hxy) hx hu j i
    have he' : A.op j i x w = g x :=
      VolterraRestart.op_on_good A L hx hu hu.1.coeFn_toLp j i
    rw [← he, ← he', dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub]
    exact (A.op j i x).le_of_opNorm_le (hb i x hx) _
  have hid : Tendsto (fun x => x) (𝓝[≠] t) (𝓝 t) := nhdsWithin_le_nhds
  have hgap : Tendsto (fun x => |x-t|) (𝓝[≠] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sub_self, abs_zero] using
      (hid.sub_const t).abs, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact abs_pos.mpr (sub_ne_zero.mpr hx)
  have hmin : Tendsto (fun x => min x t) (𝓝[≠] t) (𝓝 t) := by
    simpa only [min_self] using hid.min (tendsto_const_nhds (x := t))
  have h := ((hmin.rpow_const (p := -Window.loss j) (Or.inl ht.ne')).const_mul C).mul
    ((h₀.comp hgap).dist (tendsto_const_nhds (x := w)))
  rw [dist_self, mul_zero] at h
  rw [continuousAt_iff_punctured_nhds, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hid.eventually (lt_mem_nhds ht), self_mem_nhdsWithin] with x hx hne
  change dist (g x) (g t) ≤ C * min x t ^ (-Window.loss j) * dist (f |x-t|) w
  rcases lt_or_gt_of_ne (show x ≠ t from hne) with hxt|htx
  · rw [min_eq_left hxt.le, abs_sub_comm, abs_of_pos (sub_pos.mpr hxt), dist_comm (g x)]
    exact hdist x t hx hxt
  · rw [min_eq_right htx.le, abs_of_pos (sub_pos.mpr htx)]
    exact hdist t x ht htx

open FixedDomain

local instance : Fact (1 ≤ ENNReal.ofReal (2:ℝ)) := exponent_fact one_lt_two

private theorem regular
    (hK : Body K) (A : Inputs K T P a 2) (L : VolterraRestart.Laws K T P a 2)
    (hp : VolterraSolenoidal.StokesParts K T a 2 0)
    (hs : StokesConsequences.VelocityLaw K T)
    (ht : StokesConsequences.Transverse K T)
    (hc : DuhamelTrace.StokesVelocity K T)
    (hu : Probe (exterior K a) u) :
    Regular (exterior K a) (fun r => T.forward a 0 r 0 u) u := by
  let Ω := exterior K a
  let U := fun r => T.forward a 0 r 0 u
  have hd := Geometry.datum_of_smoothTest hu.1 hu.2
  have hg : Good Ω 2 u := by
    simpa only [Ω, Good, ENNReal.ofReal_ofNat, Datum] using hd
  have hm (r : ℝ) (hr : 0 < r) (j : Bool) (i : Fin 2) :
      MemLp (Window.component j i (U r)) 2 (dx Ω) := by
    simpa only [ENNReal.ofReal_ofNat] using
      component_mem A.stokes A.lower A.upper A.scale hg hr j i
  have hsol (r : ℝ) (hr : 0 < r) := L.solenoidal r hr u hg
  have hz (r : ℝ) (hr : 0 < r) : ZeroTrace Ω (U r) (grad (U r)) := by
    refine StokesZeroTrace.zeroTrace hK A.scale.1 ⟨hm r hr false 0,hsol r hr⟩
      (memLp_pi_iff.mpr fun i => hm r hr true i) ?_
    intro i g htest
    fin_cases i
    · exact hp r hr u hg g htest
    · exact ht a A.scale u hu r hr g htest
  have h₀ := hc a A.scale u hu.1 hu.2
  have hcont (r : ℝ) (hr : 0 < r) (j : Bool) (i : Fin 2) :
      ContinuousAt (fun x => two Ω (Window.component j i (U x))) r := by
    have hf := free_cont A L hg (by simpa only [ENNReal.ofReal_ofNat] using h₀) j i hr
    have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hf.tendsto
    apply two_limit ((show ∀ᶠ x in 𝓝 r, 0 < x from lt_mem_nhds hr).mono
      fun x hx => hm x hx j i) (hm r hr j i)
    have he (x : ℝ) (hx : 0 < x) :=
      free_ae A.stokes A.lower A.upper A.scale hg hx j i
    refine Tendsto.congr' ?_ hl
    filter_upwards [lt_mem_nhds hr] with x hx
    exact (eLpNorm_congr_ae ((he x hx).sub (he r hr))).trans
      (by rw [ENNReal.ofReal_ofNat])
  exact ⟨hd.1,hsol,hz,(hs a A.scale u (DuhamelForward.test_mem hu.1 _) hd.2).1,
    two_limit (Eventually.mono self_mem_nhdsWithin fun r hr => hm r hr false 0) hd.1 h₀,
    fun r hr => hcont r hr false 0,fun r hr i => hcont r hr true i⟩

/-- At zero speed the Stokes action on compact smooth solenoidal data
is symmetric. Only the velocity trace is used at time zero. -/
theorem symmetric {K : Set Plane} {D : FixedDomain.Data}
    (H : ClassicalData.BaseVelocity K D)
    (hs : StokesConsequences.VelocityLaw K D.raw)
    (ht : StokesConsequences.Transverse K D.raw)
    (hc : DuhamelTrace.StokesVelocity K D.raw) :
    ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ t > 0, ∀ f g, DualMild.Probe (exterior K a) f →
      DualMild.Probe (exterior K a) g →
      pairing (exterior K a) (D.stokesAt a t f) g =
        pairing (exterior K a) f (D.stokesAt a t g) := by
  intro a ha t hpos f g hf hg
  have hscale : StokesScaling K D.raw D.stokes := by
    intro a ha s t _ q _ f _ _ y _
    simp only [pull, Data.raw, Data.stokesAt, inv_smul_smul₀ ha.1.ne']
  have hS := uniform_stokes H.body hscale H.estimates
  have hP := uniform_projection (D.projectionScaling H.body H.normal) H.bound
  have A := H.low.inputs hS hP ha one_lt_two le_rfl
  have L := H.restart a ha 2 one_lt_two le_rfl
  have hp := H.parts a ha 2 one_lt_two le_rfl
  simpa only [Data.raw, sub_zero] using
    endpoints (GraphApprox.density H.body ha.1)
      (regular H.body A L hp hs ht hc hf) (regular H.body A L hp hs ht hc hg) hpos

end Finn.StokesReciprocity
