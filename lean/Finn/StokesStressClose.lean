-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ClassicalDiagonal
public import Finn.VolterraRestartStressVelocity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.StokesStressClose

open ClassicalData ClassicalDiagonal FixedDomain Window VolterraSpace
open VolterraRestart (scalarGradient scalarGradient_mem scalarGradient_pair)

/-! Close the projected Stokes divergence at a fixed scale, lag and exponent.
Only compactly supported smooth stresses are differentiated. -/

variable {Ω : Set Plane} {q : ℝ} {p : ℝ≥0∞} {F : Force}

/-- With compact support in the open domain, cut a smooth approximation
back into the domain using a multiplier of norm at most one. -/
private theorem compact_approx (ho : IsOpen Ω) {S : Set Plane} (hS : IsCompact S)
    (hsub : S ⊆ Ω) (hp : 1 ≤ p) (ht : p ≠ ⊤) (hF : MemLp F p (dx Ω))
    (hs : Function.support F ⊆ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Force, SmoothTest Ω G ∧ eLpNorm (G - F) p (dx Ω) ≤ ENNReal.ofReal ε := by
  obtain ⟨L,hL,hSL,hLΩ⟩ := exists_compact_between hS ho hsub
  obtain ⟨χ,hχ,hχ01,hχs,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hS.isClosed hSL
  have hχL : tsupport χ ⊆ L := by
    rw [tsupport, hχs]
    exact closure_minimal interior_subset hL.isClosed
  have : IsFiniteMeasureOnCompacts (dx Ω) := by unfold dx; infer_instance
  obtain ⟨u,hu,hu',hfu⟩ := hF.exist_eLpNorm_sub_le ht hp hε
  let G := χ • u
  have hg : SmoothTest Ω G := ⟨hχ.smul hu', hu.smul_left,
    (tsupport_smul_subset_left χ u).trans (hχL.trans hLΩ)⟩
  have heq : F - G = χ • (F - u) := by
    funext y
    by_cases h : F y = 0
    · simp [G, h]
    · simp [G, (hχ1 y).mp (hs h)]
  refine ⟨G,hg,?_⟩
  rw [eLpNorm_sub_comm]
  refine (eLpNorm_mono (hF.sub (test_mem hg p)).aestronglyMeasurable ?_).trans hfu
  intro y
  have hy := hχ01 (mem_range_self y)
  rw [heq, Pi.smul_apply', norm_smul, Real.norm_of_nonneg hy.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hy.2

/-- Exhaust the fluid by compact sets and approximate the truncated tensors.
The part lost near the boundary and at infinity tends to zero in Lᵖ. -/
theorem stress_density (ho : IsOpen Ω) (hp : 1 ≤ p) (ht : p ≠ ⊤) (hF : MemLp F p (dx Ω)) :
    ∃ U : ℕ → Force, (∀ n, SmoothTest Ω (U n)) ∧
      Tendsto (fun n => eLpNorm (U n - F) p (dx Ω)) atTop (𝓝 0) := by
  have : LocallyCompactSpace Ω := ho.locallyCompactSpace
  let S (n : ℕ) : Set Plane := Subtype.val '' compactCovering Ω n
  have hc (n) : IsCompact (S n) :=
    (isCompact_compactCovering Ω n).image continuous_subtypeVal
  have hs (n) : S n ⊆ Ω := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  let V (n : ℕ) := (S n).indicator F
  have hm (n) : MemLp (V n) p (dx Ω) := hF.indicator (hc n).measurableSet.nullMeasurableSet
  have hd (n) := ((hm n).sub hF).aestronglyMeasurable
  have h0 := (zero_lt_one.trans_le hp).ne'
  have hpos := ENNReal.toReal_pos h0 ht
  have hlim : Tendsto (fun n => ∫⁻ y, ‖(V n - F) y‖ₑ ^ p.toReal ∂dx Ω) atTop
      (𝓝 (∫⁻ _ : Plane, (0 : ℝ≥0∞) ∂dx Ω)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun y => ‖F y‖ₑ ^ p.toReal)
      (fun n => (hd n).eNorm.pow_const _) (fun n => ae_of_all _ fun y => ?_)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top h0 ht hF.eLpNorm_lt_top).ne ?_
    · by_cases hy : y ∈ S n <;> simp [V, hy, ENNReal.zero_rpow_of_pos hpos]
    · filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
      obtain ⟨j,hj⟩ := exists_mem_compactCovering (⟨y,hy⟩ : Ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j] with n hn
      have hy' : y ∈ S n := ⟨⟨y,hy⟩, compactCovering_subset Ω hn hj, rfl⟩
      simp [V, hy', ENNReal.zero_rpow_of_pos hpos]
  rw [lintegral_zero] at hlim
  have htend := hlim.ennrpow_const (1 / p.toReal)
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos)] at htend
  have hv : Tendsto (fun n => eLpNorm (V n - F) p (dx Ω)) atTop (𝓝 0) :=
    htend.congr fun n => (eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht (hd n)).symm
  obtain ⟨δ,_,hδ,hδ0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have he : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hδ0
  have hsup (n) : Function.support (V n) ⊆ S n := by
    intro y hy
    by_contra h
    exact hy (indicator_of_notMem h F)
  choose U hu hu' using fun n => compact_approx ho (hc n) (hs n) hp ht (hm n) (hsup n) (hδ n)
  have h := he.add hv
  rw [zero_add] at h
  refine ⟨U,hu,tendsto_const_nhds.squeeze h (fun _ => zero_le) fun n => ?_⟩
  rw [← sub_add_sub_cancel (U n) (V n) F]
  exact (eLpNorm_add_le hp).trans (add_le_add (hu' n) le_rfl)

/-- The Cauchy criterion in terms of the chosen representatives. -/
private theorem cauchy_iff {E : Type} [NormedAddCommGroup E] [Fact (1 ≤ p)]
    {u : ℕ → Plane → E} (hu : ∀ n, MemLp (u n) p (dx Ω)) :
    CauchySeq (fun n => (hu n).toLp (u n)) ↔
      Tendsto (fun z : ℕ × ℕ => eLpNorm (u z.1 - u z.2) p (dx Ω)) atTop (𝓝 0) := by
  rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
  exact tendsto_congr fun z =>
    eLpNorm_congr_ae ((hu z.1).coeFn_toLp.sub (hu z.2).coeFn_toLp)

/-- A finite Lipschitz bound on pairs of approximants makes their images
Cauchy in Lᵖ, hence gives a strong limit. -/
private theorem image_limit [Fact (1 ≤ p)] {U : ℕ → Force} {v : ℕ → Field}
    (hF : MemLp F p (dx Ω)) (hU : ∀ n, MemLp (U n) p (dx Ω))
    (hv : ∀ n, MemLp (v n) p (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (U n - F) p (dx Ω)) atTop (𝓝 0))
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hb : ∀ n m, eLpNorm (v n - v m) p (dx Ω) ≤ C * eLpNorm (U n - U m) p (dx Ω)) :
    ∃ w : Field, MemLp w p (dx Ω) ∧
      Tendsto (fun n => eLpNorm (v n - w) p (dx Ω)) atTop (𝓝 0) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU F hF).mpr hl
  have hc := (cauchy_iff hU).mp h.cauchySeq
  have hmul := ENNReal.Tendsto.const_mul hc (Or.inr hC.ne)
  rw [mul_zero] at hmul
  have hc' := (cauchy_iff hv).mpr (tendsto_const_nhds.squeeze hmul
    (fun _ => zero_le) fun z => hb z.1 z.2)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc'
  refine ⟨w,Lp.memLp w,?_⟩
  rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hv _ (Lp.memLp w), Lp.toLp_coeFn]
  exact hw

/-- Whole-plane gradient tests retain the zero normal trace in the limit. -/
theorem solenoidal_limit (hq : 1 < q) {v : ℕ → Field} {w : Field}
    (hw : MemLp w (ENNReal.ofReal q) (dx Ω))
    (hv : ∀ n, MemLp (v n) (ENNReal.ofReal q) (dx Ω))
    (hs : ∀ n, Solenoidal Ω (v n))
    (hl : Tendsto (fun n => eLpNorm (v n - w) (ENNReal.ofReal q) (dx Ω)) atTop (𝓝 0)) :
    Solenoidal Ω w := by
  intro φ hφ
  have hc := Real.HolderConjugate.conjExponent hq
  have hg : MemLp (scalarGradient φ) (ENNReal.ofReal (Real.conjExponent q)) (dx Ω) :=
    scalarGradient_mem hφ _
  have h := pairing_limit hc hw hg hv (fun _ => hg) hl (by simp)
  rw [← scalarGradient_pair]
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n =>
    ((scalarGradient_pair Ω (v n) φ).trans (hs n φ hφ)).symm)

/-- The stress operator at one finite exponent, with a smooth graph
approximation for every datum in its Lᵠ domain. -/
theorem close {K : Set Plane} {D : FixedDomain.Data} (H : ClassicalData.Symmetric K D)
    {a τ q : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < τ) (hq : 2 ≤ q)
    (hb : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ F G : Force,
      SmoothTest (exterior K a) F → SmoothTest (exterior K a) G →
      let Ω := exterior K a
      eLpNorm (ClassicalData.vel D a τ (ClassicalData.div F) -
        ClassicalData.vel D a τ (ClassicalData.div G)) (ENNReal.ofReal q) (dx Ω) ≤
        C * eLpNorm (F - G) (ENNReal.ofReal q) (dx Ω)) :
    ∃ R : Force → Field, ClassicalData.Divergence (exterior K a) (ENNReal.ofReal q)
      (ClassicalData.vel D a τ) R := by
  let Ω := exterior K a
  let Q := ENNReal.ofReal q
  let S (F : Force) := vel D a τ (ClassicalData.div F)
  have hq' := one_lt_two.trans_le hq
  let := exponent_fact hq'
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨_,_,hP⟩ := uniform_projection (D.projectionScaling H.body H.normal) H.bound q hq'
  have hsol (G : Force) (hG : SmoothTest Ω G) : Solenoidal Ω (S G) := by
    obtain ⟨hm,hs,_⟩ := hP a ha _ (div_mem hG Q)
    exact (H.velocity a ha τ ht q hq _ hm hs).1
  have hex (F : Force) (hF : MemLp F Q (dx Ω)) :
      ∃ w : Field, MemLp w Q (dx Ω) ∧ Solenoidal Ω w ∧
        ∃ U : ℕ → Force, (∀ n, SmoothTest Ω (U n)) ∧
          Tendsto (fun n => eLpNorm (U n - F) Q (dx Ω)) atTop (𝓝 0) ∧
          Tendsto (fun n => eLpNorm (S (U n) - w) Q (dx Ω)) atTop (𝓝 0) := by
    obtain ⟨U,hU,hl⟩ := stress_density (VolterraBridge.open_domain H.body a)
      (exponent_fact hq').out ENNReal.ofReal_ne_top hF
    have hv (n) : MemLp (S (U n)) Q (dx Ω) :=
      (H.extension a ha τ ht q hq' _ (div_mem (hU n) Q)).1
    obtain ⟨w,hw,hw'⟩ := image_limit hF (fun n => test_mem (hU n) Q) hv hl hC
      (fun n m => hb _ _ (hU n) (hU m))
    exact ⟨w,hw,solenoidal_limit hq' hw hv (fun n => hsol _ (hU n)) hw',U,hU,hl,hw'⟩
  choose! R hR using hex
  exact ⟨R,hR⟩

end Finn.StokesStressClose
