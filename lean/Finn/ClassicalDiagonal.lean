-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ClassicalData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ClassicalDiagonal

open Window VolterraSpace FixedDomain ClassicalData

/-! Diagonal Stokes duality at one positive lag. Strong extension on each
side transfers the Hilbert identity to conjugate exponents. For the stress,
only the smooth compact approximants are differentiated. -/

variable {Ω K : Set Plane} {D : Data} {a τ s t q p : ℝ} {f g : Field}

/-- Joint continuity of the integral pairing under strong convergence
at the two conjugate exponents. -/
theorem pairing_limit (hc : q.HolderConjugate p)
    {u v : ℕ → Field}
    (hf : MemLp f (ENNReal.ofReal q) (dx Ω)) (hg : MemLp g (ENNReal.ofReal p) (dx Ω))
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q) (dx Ω))
    (hv : ∀ n, MemLp (v n) (ENNReal.ofReal p) (dx Ω))
    (lu : Tendsto (fun n => eLpNorm (u n - f) (ENNReal.ofReal q) (dx Ω)) atTop (𝓝 0))
    (lv : Tendsto (fun n => eLpNorm (v n - g) (ENNReal.ofReal p) (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => pairing Ω (u n) (v n)) atTop (𝓝 (pairing Ω f g)) := by
  let := exponent_fact hc.lt
  let := exponent_fact hc.symm.lt
  have hu' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu f hf).mpr lu
  have hv' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv g hg).mpr lv
  have hB : Continuous (fun z : X Ω q × X Ω p => DuhamelPair.bilinear Ω hc z.1 z.2) :=
    ((DuhamelPair.bilinear Ω hc).continuous.comp continuous_fst).clm_apply continuous_snd
  have h := (hB.tendsto _).comp (hu'.prodMk_nhds hv')
  rw [← DuhamelPair.pair_eq hc hf.coeFn_toLp hg.coeFn_toLp]
  exact h.congr fun n => DuhamelPair.pair_eq hc (hu n).coeFn_toLp (hv n).coeFn_toLp

/-- Symmetry for arbitrary input fields, before restricting the high
exponent datum to the solenoidal subspace. -/
theorem velocity_pair (H : Symmetric K D) (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < τ)
    (hc : q.HolderConjugate p)
    (hf : MemLp f (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a))) :
    pairing (exterior K a) (vel D a τ f) g = pairing (exterior K a) f (vel D a τ g) := by
  have hq := H.extension a ha τ ht q hc.lt
  have hp := H.extension a ha τ ht p hc.symm.lt
  obtain ⟨hsf,u,hu,lu,lsu⟩ := hq f hf
  obtain ⟨hsg,v,hv,lv,lsv⟩ := hp g hg
  have hl := pairing_limit hc hsf hg (fun n => (hq _ (hu n).1).1)
    (fun n => (hv n).1) lsu lv
  have hr := pairing_limit hc hf hsg (fun n => (hu n).1)
    (fun n => (hp _ (hv n).1).1) lu lsv
  exact tendsto_nhds_unique (hl.congr fun n =>
    H.hilbert a ha τ ht _ _ (hu n).2 (hv n).2) hr

variable {F : Force} {v : Field}

theorem test_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Plane → E} (hu : SmoothTest Ω u) (Q : ℝ≥0∞) : MemLp u Q (dx Ω) :=
  (hu.1.continuous.memLp_of_hasCompactSupport (μ := volume) hu.2.1).restrict Ω

theorem column_test (hF : SmoothTest Ω F) (i : Fin 2) :
    SmoothTest Ω (fun x => F x i) :=
  ⟨contDiff_pi.mp hF.1 i, hF.2.1.comp_left (g := fun A : Tensor => A i) rfl,
    (tsupport_comp_subset (g := fun A : Tensor => A i) rfl F).trans hF.2.2⟩

theorem div_mem (hF : SmoothTest Ω F) (Q : ℝ≥0∞) :
    MemLp (ClassicalData.div F) Q (dx Ω) :=
  memLp_finsetSum _ fun i _ => test_mem (EnergyTest.smooth_dx (column_test hF i) i) Q

theorem stress_sum (hc : q.HolderConjugate p)
    (hF : MemLp F (ENNReal.ofReal q) (dx Ω))
    (hd : ∀ i, MemLp (Dx i v) (ENNReal.ofReal p) (dx Ω)) :
    (∫ x, pair (F x) (grad v x) ∂dx Ω) = ∑ i, pairing Ω (fun x => F x i) (Dx i v) := by
  let := hc.ennrealOfReal
  unfold pair grad pairing
  exact integral_finsetSum _ fun i _ => Finn.Tested.integrable_inner (hF.eval i) (hd i)

theorem swap (Ω : Set Plane) (f g : Field) : pairing Ω f g = pairing Ω g f :=
  integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

/-- Integrate by parts inside the open fluid region on each column.
The two column sums are integrable by Hölder. -/
theorem div_parts (ho : IsOpen Ω) (hc : q.HolderConjugate p)
    (hF : SmoothTest Ω F) (hv : ContDiffOn ℝ 1 v Ω)
    (hm : MemLp v (ENNReal.ofReal p) (dx Ω))
    (hd : ∀ i, MemLp (Dx i v) (ENNReal.ofReal p) (dx Ω)) :
    pairing Ω (ClassicalData.div F) v = -(∫ x, pair (F x) (grad v x) ∂dx Ω) := by
  let := hc.ennrealOfReal
  have hi (i : Fin 2) : Integrable
      (fun x => inner ℝ (Dx i (fun y => F y i) x) (v x)) (dx Ω) :=
    Finn.Tested.integrable_inner
      (test_mem (EnergyTest.smooth_dx (column_test hF i) i) (ENNReal.ofReal q)) hm
  rw [stress_sum hc (test_mem hF _) hd, ← Finset.sum_neg_distrib]
  simp only [pairing, ClassicalData.div, sum_inner]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change pairing Ω (Dx i (fun y => F y i)) v = -pairing Ω (fun y => F y i) (Dx i v)
  rw [swap _ _ v, swap _ _ (Dx i v), VolterraBridge.parts ho hv (column_test hF i) i, neg_neg]

theorem stress_limit (hc : q.HolderConjugate p) {U : ℕ → Force}
    (hF : MemLp F (ENNReal.ofReal q) (dx Ω))
    (hU : ∀ n, MemLp (U n) (ENNReal.ofReal q) (dx Ω))
    (hu : Tendsto (fun n => eLpNorm (U n - F) (ENNReal.ofReal q) (dx Ω)) atTop (𝓝 0))
    (hd : ∀ i, MemLp (Dx i v) (ENNReal.ofReal p) (dx Ω)) :
    Tendsto (fun n => -(∫ x, pair (U n x) (grad v x) ∂dx Ω)) atTop
      (𝓝 (-(∫ x, pair (F x) (grad v x) ∂dx Ω))) := by
  simp_rw [stress_sum hc hF hd, fun n => stress_sum hc (hU n) hd]
  refine Tendsto.neg (tendsto_finsetSum _ fun i _ => ?_)
  refine pairing_limit hc (hF.eval i) (hd i) (fun n => (hU n).eval i)
    (fun _ => hd i) (tendsto_const_nhds.squeeze hu (fun _ => zero_le) ?_) (by simp)
  intro n
  exact eLpNorm_mono (((hU n).eval i).sub (hF.eval i)).aestronglyMeasurable
    (fun x => norm_le_pi_norm ((U n - F) x) i)

/-- The gradient bound on the dual side uses only the scaled one-body
estimates and the projected datum. -/
theorem gradient_mem (H : Symmetric K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (ht : 0 < τ) (hp : 1 < p) (hp₂ : p ≤ 2)
    (hg : MemLp g (ENNReal.ofReal p) (dx (exterior K a))) (i : Fin 2) :
    MemLp (Dx i (vel D a τ g)) (ENNReal.ofReal p) (dx (exterior K a)) := by
  have hscale : StokesScaling K D.raw D.stokes := by
    intro a ha s t _ q _ f _ _ y _
    simp only [pull, Data.raw, Data.stokesAt, inv_smul_smul₀ ha.1.ne']
  have hs := uniform_stokes H.body hscale H.estimates
  have hP := uniform_projection (D.projectionScaling H.body H.normal) H.bound
  obtain ⟨_,_,h⟩ := hP p hp
  obtain ⟨hm,hn,_⟩ := h a ha g hg
  have hgood : Good (exterior K a) p (D.projection a g) := ⟨hm,hn⟩
  simpa only [component, ite_true, Data.raw, sub_zero, vel] using
    component_mem hs hp hp₂ ha hgood ht true i

/-- Transfer the derivative on compact tensors first. The two limits use
the defining strong convergence of the stress action and of its data. -/
theorem stress_pair_of_extension (H : Symmetric K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hst : s < t) (hq : 2 ≤ q)
    {R : Force → Field}
    (hrsp : Divergence (exterior K a) (ENNReal.ofReal q) (vel D a (t-s)) R)
    (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    pairing (exterior K a) (R F) g =
      -(∫ x, pair (F x) (grad (vel D a (t-s) g) x) ∂dx (exterior K a)) := by
  have ht := sub_pos.mpr hst
  have hc := Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)
  have hp₂ := conj_le_two hq
  have hd := gradient_mem H ha ht hc.symm.lt hp₂ hg
  have hv := H.interior a ha _ ht _ hc.symm.lt hp₂ _ hg
  have hm := (H.extension a ha _ ht _ hc.symm.lt _ hg).1
  obtain ⟨hr,_,U,hU,hu,hs⟩ := hrsp F hF
  have hdU (n : ℕ) := div_mem (hU n) (ENNReal.ofReal q)
  have hl := pairing_limit hc hr hg
    (fun n => (H.extension a ha _ ht _ hc.lt _ (hdU n)).1) (fun _ => hg) hs (by simp)
  have hlim := stress_limit hc hF (fun n => test_mem (hU n) _) hu hd
  refine tendsto_nhds_unique hl (hlim.congr fun n => Eq.symm ?_)
  exact (velocity_pair H ha ht hc (hdU n) hg).trans
    (div_parts (VolterraBridge.open_domain H.body a) hc (hU n) hv hm hd)

theorem stress_pair (H : Fixed K D) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hst : s < t) (hq : 2 ≤ q)
    (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    pairing (exterior K a) (D.stress a t s F) g =
      -(∫ x, pair (F x) (grad (vel D a (t-s) g) x) ∂dx (exterior K a)) :=
  stress_pair_of_extension H.toSymmetric ha hst hq (H.divergence a ha s t hst q hq) hF hg

theorem raw_flow (D : Data) (b : Bool) (a : ℝ) (h : Speed) (t s : ℝ) :
    flow D.raw b a h t s = D.stokesAt a (t-s) := by
  cases b
  · rfl
  · change D.stokesAt a (-s - -t) = _
    rw [neg_sub_neg]

/-- The two diagonal adjoint identities for the raw Stokes family. -/
theorem diagonal (H : Fixed K D) : DuhamelOff.Diagonal K D.raw D.projection := by
  intro a ha h _ s t hst q hq g Ω hg
  have ht := sub_pos.mpr hst
  have hc := Real.HolderConjugate.conjExponent (one_lt_two.trans_le hq)
  constructor
  · intro b f hf _
    rw [raw_flow, raw_flow, neg_sub_neg]
    have he := (H.velocity a ha _ ht q hq f hf.1 hf.2).2
    exact (VolterraBridge.congr_left he g).trans (velocity_pair H.toSymmetric ha ht hc hf.1 hg)
  · intro F hF _
    exact stress_pair H ha hst hq hF hg

end Finn.ClassicalDiagonal
