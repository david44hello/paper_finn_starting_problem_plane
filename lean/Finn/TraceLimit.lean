-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TranslateLimitCompact
public import Finn.CapacityEnergy
public import Finn.TraceLimitSlice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.TraceLimit

open Finn.TranslateLimit

/-! Section 5. Boundary values of the regular representative and its time translates. -/

variable {Ω K : Set Plane} {E U u₀ : Field} {h : ℝ → ℝ} {v V u : Flow}
  {a M : ℝ} {d : ℕ → ℝ} {w : ℕ → Flow}

/-- Compatibility of graph closure with classical boundary values. -/
def SpatialTrace (Ω : Set Plane) : Prop :=
  ∀ {z F : Field} {G : Force}, ZeroTrace Ω z G → ContinuousOn F (closure Ω) →
    z =ᵐ[dx Ω] F → ∀ y ∈ frontier Ω, F y = 0

/-- On a good line, a connected interval avoiding all trace zeros cannot
leave the fluid if it meets it. -/
private theorem line_stays {F : Field} {i : Fin 2} {x : ℝ} {I : Set ℝ}
    (ho : IsOpen Ω) (hI : IsPreconnected I)
    (htr : ∀ r ∈ frontier (line i x ⁻¹' Ω), F (line i x r) = 0)
    (hne : ∀ r ∈ I, line i x r ∈ closure Ω → F (line i x r) ≠ 0)
    {s : ℝ} (hs : s ∈ I) (hsΩ : line i x s ∈ Ω) : MapsTo (line i x) I Ω := by
  let A := line i x ⁻¹' Ω
  have hl := (line_contDiff i x).continuous
  have hA : IsOpen A := ho.preimage hl
  have hc : MapsTo (line i x) (closure A) (closure Ω) :=
    (show MapsTo (line i x) A Ω from fun _ h => h).closure hl
  have hmem (t : ℝ) (ht : t ∈ I) (ht' : t ∈ closure A) : t ∈ A := by
    by_contra hn
    exact hne t ht (hc ht') (htr t ⟨ht',fun h => hn (interior_subset h)⟩)
  have hcover : I ⊆ A ∪ (closure A)ᶜ :=
    fun t ht => or_iff_not_imp_left.mpr fun hn hc' => hn (hmem t ht hc')
  intro t ht
  by_contra hn
  obtain ⟨r,_,hr,hr'⟩ := hI A (closure A)ᶜ hA isClosed_closure.isOpen_compl hcover
    ⟨s,hs,hsΩ⟩ ⟨t,ht,fun hc' => hn (hmem t ht hc')⟩
  exact hr' (subset_closure hr)

/-- It suffices that both sides of the boundary have interior points
arbitrarily close. Join a nearby fluid point and an interior obstacle point
by a horizontal and a vertical segment on good lines. -/
theorem spatialTrace_of_open (ho : IsOpen Ω)
    (hd : frontier Ω ⊆ closure (interior Ωᶜ)) : SpatialTrace Ω := by
  intro z F G hz hc he y hy
  by_contra hn
  have hne : ∀ᶠ p in 𝓝 y, p ∈ closure Ω → F p ≠ 0 :=
    eventually_nhdsWithin_iff.mp
      ((hc y (frontier_subset_closure hy)).eventually (isOpen_ne.mem_nhds hn))
  obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp hne
  obtain ⟨l,r,hx,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨b,t,hy',hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  let R := Ioo l r ×ˢ Ioo b t
  have hR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hRy := hR.mem_nhds (show y ∈ R from ⟨hx,hy'⟩)
  have hnon (p : Plane) (hp : p ∈ R) : p ∈ closure Ω → F p ≠ 0 :=
    hST ⟨hI hp.1,hJ hp.2⟩
  have hhor := Measure.dense_of_ae (slice_trace ho hz hc he 0)
  have hver := Measure.dense_of_ae (slice_trace ho hz hc he 1)
  obtain ⟨p,hp,hpR,hpΩ⟩ := (dense_univ.prod hhor).exists_mem_open (hR.inter ho)
    (mem_closure_iff_nhds.mp (frontier_subset_closure hy) _ hRy)
  obtain ⟨q,hq,hqR,hqΩ⟩ := (hver.prod dense_univ).exists_mem_open (hR.inter isOpen_interior)
    (mem_closure_iff_nhds.mp (hd hy) _ hRy)
  have hcorner : (q.1,p.2) ∈ Ω :=
    line_stays ho isPreconnected_Ioo hp.2 (fun s hs => hnon (s,p.2) ⟨hs,hpR.2⟩)
      hpR.1 hpΩ hqR.1
  have hq' : q ∈ Ω :=
    line_stays ho isPreconnected_Ioo hq.1 (fun s hs => hnon (q.1,s) ⟨hqR.1,hs⟩)
      hpR.2 hcorner hqR.2
  exact (interior_subset hqΩ) hq'

/-- If the negative side were absent near a boundary point, the local
defining function would attain a local minimum there. -/
theorem frontier_body (hK : Body K) : frontier K ⊆ closure (interior K) := by
  intro x hx
  obtain ⟨U,hU,hxU,ρ,hρ,h0,hd,hKρ⟩ := hK.2.2.2.2.2 x hx
  by_contra hn
  have hmin : IsLocalMin ρ x := by
    filter_upwards [hU.mem_nhds hxU, isClosed_closure.isOpen_compl.mem_nhds hn] with z hz hz'
    rw [h0]
    by_contra! hneg
    apply hz'
    apply subset_closure
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hU.mem_nhds hz,
      (hρ.continuousOn.continuousAt (hU.mem_nhds hz)).eventually (gt_mem_nhds hneg)]
      with w hw hw'
    exact (hKρ w hw).mpr (le_of_lt hw')
  exact hd hmin.fderiv_eq_zero

theorem spatialTrace (hK : Body K) (ha : 0 < a) : SpatialTrace (exterior K a) := by
  have hs : IsHomeomorph (fun x : Plane => a • x) := isHomeomorph_smul₀ ha.ne'
  apply spatialTrace_of_open (Ω := exterior K a)
    (hK.2.2.1.image hs.continuous).isClosed.isOpen_compl
  rw [exterior, frontier_compl, compl_compl, ← hs.image_frontier,
    ← hs.image_interior, ← hs.image_closure]
  exact image_mono (frontier_body hK)

/-- On each finite late interval the trace holds for almost every time.
Continuity of the same representative in time removes the exceptional set. -/
theorem late_trace (htr : SpatialTrace Ω) (hh : Start h)
    (hv : WeakSolution Ω E h u₀ v) (hc : Continuous E) (hr : Regular Ω v V)
    {t : ℝ} (ht : 3 < t) {y : Plane} (hy : y ∈ frontier Ω) :
    V t y = -E y := by
  obtain ⟨hrep,C,α,hα,hreg⟩ := hr
  have hcont := hreg.continuousOn hα
  have htime : ContinuousOn (fun s => V s y) (Ioo 3 (t+1)) :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs.1.le,frontier_subset_closure hy⟩)
  obtain ⟨G,_,hG⟩ := (hv.2.2.2.1 (t+1) (by linarith)).2.2
  have hae : (fun s => V s y) =ᵐ[volume.restrict (Ioo 3 (t+1))] (fun _ => -E y) := by
    have hsub : Ioo 3 (t+1) ⊆ Ioo 0 (t+1) := Ioo_subset_Ioo (by norm_num) le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub hG] with s hs hsG
    have hspace : ContinuousOn (V s) (closure Ω) :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨hs.1.le,hx⟩)
    have heq : v s + h s • E =ᵐ[dx Ω] V s + E := by
      rw [hh.2.2.2 s (by linarith [hs.1]), one_smul]
      exact (hrep s hs.1.le).add EventuallyEq.rfl
    exact eq_neg_of_add_eq_zero_left (htr hsG (hspace.add hc.continuousOn) heq y hy)
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioo htime continuous_const.continuousOn
    (show t ∈ Ioo 3 (t+1) from ⟨ht,by linarith⟩)

/-- Only convergence on the singleton consisting of the requested time
and boundary point is needed. This works before proving stationarity. -/
theorem limit_trace (htr : SpatialTrace Ω) (hh : Start h)
    (hv : WeakSolution Ω E h u₀ v) (hc : Continuous E)
    (p : Profiles Ω v M d w u) (s : ℝ) {y : Plane} (hy : y ∈ frontier Ω) :
    u s y = -E y := by
  obtain ⟨V,hV,ht⟩ := p.translates
  let x : Cylinder Ω := (s,⟨y,frontier_subset_closure hy⟩)
  have hl : Tendsto (fun n => V (s + d n) y) atTop (𝓝 (u s y)) :=
    (ht {x} isCompact_singleton).tendsto_at (mem_singleton x)
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [p.times.eventually (eventually_gt_atTop (3-s))] with n hn
  exact (late_trace htr hh hv hc hV (show 3 < s + d n by linarith) hy).symm

theorem noSlip_of_trace (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (htr : SpatialTrace (exterior K a)) (hE : Lift E) (hh : Start h)
    (hv : WeakSolution (exterior K a) E h u₀ v)
    (p : Profiles (exterior K a) v M d w u) :
    ∀ y ∈ frontier (exterior K a), u 0 y = -e₁ := by
  intro y hy
  have ho : IsOpen (exterior K a) :=
    (hK.2.2.1.image (show Continuous (fun z : Plane => a • z) by fun_prop)).isClosed.isOpen_compl
  have hout : y ∈ (exterior K a)ᶜ := by
    have hnot := hy.2
    rwa [ho.interior_eq] at hnot
  have hy' : radius y < a := Capacity.body_subset_disk hK ha.1 hout
  rw [limit_trace htr hh hv hE.1.continuous p 0 hy,
    hE.2.2.2.2 y (show radius y < 1/2 by linarith [ha.2])]

/-- No-slip at time zero of any limiting profile, in the original
normalization and without a separate trace assumption. -/
theorem noSlip (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hv : WeakSolution (exterior K a) E h u₀ v)
    (p : Profiles (exterior K a) v M d w u) :
    ∀ y ∈ frontier (exterior K a), u 0 y = -e₁ :=
  noSlip_of_trace hK ha (spatialTrace hK ha.1) hE hh hv p

/-- Continuity upgrades the essential wake bound on the open tail. -/
theorem wake_bound (hfar : far ⊆ Ω) (hc : ContinuousOn U (closure Ω))
    (hx : sizeX Ω U < ⊤) {y : Plane} (hy : 2 < radius y) :
    wake y * ‖U y‖ ≤ (sizeX Ω U).toReal := by
  let f : Plane → ℝ := fun z => wake z * ‖U z‖
  let m := (sizeX Ω U).toReal
  let A := {z : Plane | 2 < radius z}
  have ho : IsOpen A := isOpen_lt continuous_const (by unfold radius; fun_prop)
  have hsub : A ⊆ far := fun z hz => (show 2 < radius z from hz).le
  have hf : ContinuousOn f A :=
    (show Continuous wake by unfold wake; fun_prop).continuousOn.mul
      (hc.mono (hsub.trans (hfar.trans subset_closure))).norm
  have hb : eLpNormEssSup f (dx far) ≤ ENNReal.ofReal m :=
    eLpNormEssSup_le_eLpNorm_top.trans (le_add_self.trans
      (ENNReal.ofReal_toReal hx.ne).symm.le)
  have he : (fun z => max (f z) m) =ᵐ[volume.restrict A] (fun _ => m) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (eNorm_ae_le_eLpNormEssSup f (dx far))] with z hz
    have hz' := hz.trans hb
    rw [Real.eNorm_eq_ofReal_abs] at hz'
    exact max_eq_right ((le_abs_self _).trans
      ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hz'))
  exact (le_max_left (f y) m).trans_eq (Measure.eqOn_open_of_ae_eq he ho
    (hf.sup continuousOn_const) continuousOn_const (show y ∈ A from hy))

theorem wake_tendsto : Tendsto wake (comap radius atTop) atTop := by
  have hr : Tendsto radius (comap radius atTop) atTop := tendsto_comap
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hr.eventually (eventually_gt_atTop (b^2 + b))] with y hy
  by_contra! hn
  have h₁ : |y.1| ≤ b^2 := by
    rw [← Real.sq_sqrt (abs_nonneg y.1)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_add_of_nonneg_right (abs_nonneg y.2)).trans hn.le) 2
  have h₂ : |y.2| ≤ b := (le_add_of_nonneg_left (Real.sqrt_nonneg |y.1|)).trans hn.le
  apply hy.not_ge
  refine le_trans ?_ (add_le_add h₁ h₂)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [sq_abs y.1, sq_abs y.2, mul_nonneg (abs_nonneg y.1) (abs_nonneg y.2)]

/-- The far-field condition of the steady problem follows from finite X size. -/
theorem tendsto_zero (hfar : far ⊆ Ω) (hc : ContinuousOn U (closure Ω))
    (hx : sizeX Ω U < ⊤) : Tendsto U (comap radius atTop) (𝓝 0) := by
  have hr : Tendsto radius (comap radius atTop) atTop := tendsto_comap
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 2),
    wake_tendsto.eventually (eventually_gt_atTop ((sizeX Ω U).toReal / ε))] with y hy hw
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left
    ((wake_bound hfar hc hx hy).trans_lt ((div_lt_iff₀ hε).mp hw))
    (show 0 ≤ wake y by unfold wake; positivity)

theorem limit_decay (hfar : far ⊆ Ω) (p : Profiles Ω v M d w u) (s : ℝ) :
    Tendsto (u s) (comap radius atTop) (𝓝 0) :=
  tendsto_zero hfar (p.cont s) ((size_at p.sizeLimit s).trans_lt ENNReal.ofReal_lt_top)

end Finn.TraceLimit
