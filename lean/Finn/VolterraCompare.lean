-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderTests
public import Finn.VolterraSolve
public import Finn.VolterraTopOperator

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraCompare
open VolterraTop

/-! Comparing Lᵠ and Lʳ representatives with the same spatial measure.
All spatial equalities are a.e. separately on each slice, so no joint
measurability or choice of a common exceptional set is required. -/

variable {Ω : Set Plane} {q r : ℝ}
  [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)]
  {x : X Ω q} {y : X Ω r}

/-- Use whole-plane tests on zero extensions. Passing to the measurable
hull preserves the restricted Lebesgue measure and removes any openness
or measurability requirement on Ω. -/
theorem ae_of_tests (h : ∀ φ : Field, SmoothTest univ φ →
    pairing Ω x φ = pairing Ω y φ) : ⇑x =ᵐ[dx Ω] ⇑y := by
  let S := toMeasurable volume Ω
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hμ : volume.restrict S = dx Ω := Measure.restrict_toMeasurable_of_sfinite Ω
  have hloc {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (z : X Ω p) :
      LocallyIntegrable (S.indicator ⇑z) (dx univ) := by
    have hm : MemLp (S.indicator ⇑z) (ENNReal.ofReal p) volume := by
      rw [memLp_indicator_iff_restrict hs.nullMeasurableSet, hμ]
      exact Lp.memLp z
    rw [show dx univ = volume from Measure.restrict_univ]
    exact hm.locallyIntegrable Fact.out
  have hpair (f φ : Field) : pairing univ (S.indicator f) φ = pairing Ω f φ := by
    unfold pairing
    rw [← hμ, dx, Measure.restrict_univ, ← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ S <;> simp [hz]
  have he := Holder.ae_of_tests isOpen_univ (hloc x) (hloc y)
    (fun φ hφ => by rw [hpair, hpair, h φ hφ])
  rw [dx, Measure.restrict_univ] at he
  have hS : ∀ᵐ z ∂dx Ω, z ∈ S := by rw [← hμ]; exact ae_restrict_mem hs
  filter_upwards [hS, ae_restrict_of_ae he] with z hz hez
  simpa only [indicator_of_mem hz] using hez

/-- The same compact smooth test at any finite exponent above one. -/
def testMap (Ω : Set Plane) (hq : 1 < q) {φ : Field} (hφ : SmoothTest univ φ) :
    X Ω q →L[ℝ] ℝ :=
  observe hq ((hφ.1.continuous.memLp_of_hasCompactSupport (μ := volume) hφ.2.1).restrict Ω)

theorem testMap_apply (hq : 1 < q) {φ : Field} (hφ : SmoothTest univ φ) (x : X Ω q) :
    testMap Ω hq hφ x = pairing Ω x φ :=
  observe_ae hq _ EventuallyEq.rfl

theorem testMap_congr (hq : 1 < q) (hr : 1 < r) {φ : Field} (hφ : SmoothTest univ φ)
    (he : ⇑x =ᵐ[dx Ω] ⇑y) : testMap Ω hq hφ x = testMap Ω hr hφ y := by
  rw [testMap_apply, testMap_apply]
  exact integral_congr_ae (he.mono fun _ h => by dsimp; rw [h])

/-- Two integrable Banach-valued orbits with equal spatial representatives
at almost every time have equal spatial representatives of their integrals. -/
theorem integral_ae {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {F : ι → X Ω q} {G : ι → X Ω r} (hq : 1 < q) (hr : 1 < r)
    (hF : Integrable F μ) (hG : Integrable G μ)
    (he : ∀ᵐ u ∂μ, ⇑(F u) =ᵐ[dx Ω] ⇑(G u)) :
    ⇑(∫ u, F u ∂μ) =ᵐ[dx Ω] ⇑(∫ u, G u ∂μ) := by
  apply ae_of_tests
  intro φ hφ
  rw [← testMap_apply hq hφ, ← testMap_apply hr hφ,
    ← (testMap Ω hq hφ).integral_comp_comm hF,
    ← (testMap Ω hr hφ).integral_comp_comm hG]
  exact integral_congr_ae (he.mono fun _ h => testMap_congr hq hr hφ h)

/-- Pointwise-in-time version for an integral over a measurable set. -/
theorem setIntegral_ae {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {s : Set ι}
    {F : ι → X Ω q} {G : ι → X Ω r} (hq : 1 < q) (hr : 1 < r)
    (hs : MeasurableSet s) (hF : IntegrableOn F s μ) (hG : IntegrableOn G s μ)
    (he : ∀ u ∈ s, ⇑(F u) =ᵐ[dx Ω] ⇑(G u)) :
    ⇑(∫ u in s, F u ∂μ) =ᵐ[dx Ω] ⇑(∫ u in s, G u ∂μ) :=
  integral_ae hq hr hF hG ((ae_restrict_mem hs).mono he)

/-- Compare convergent sums, without relying on a default value of tsum. -/
theorem hasSum_ae {ι : Type*} {F : ι → X Ω q} {G : ι → X Ω r}
    (hq : 1 < q) (hr : 1 < r) (hF : HasSum F x) (hG : HasSum G y)
    (he : ∀ n, ⇑(F n) =ᵐ[dx Ω] ⇑(G n)) :
    ⇑x =ᵐ[dx Ω] ⇑y := by
  apply ae_of_tests
  intro φ hφ
  rw [← testMap_apply hq hφ, ← testMap_apply hr hφ]
  have h := hF.mapL (testMap Ω hq hφ)
  have he' : (fun n => testMap Ω hq hφ (F n)) = fun n => testMap Ω hr hφ (G n) :=
    funext fun n => testMap_congr hq hr hφ (he n)
  rw [he'] at h
  exact h.unique (hG.mapL (testMap Ω hr hφ))

omit [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)] in
theorem smul_ae (c : ℝ) (he : ⇑x =ᵐ[dx Ω] ⇑y) :
    ⇑(c • x) =ᵐ[dx Ω] ⇑(c • y) := by
  filter_upwards [Lp.coeFn_smul c x, Lp.coeFn_smul c y, he] with z hx hy hz
  rw [hx, hy, Pi.smul_apply, Pi.smul_apply, hz]

omit [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal r)] in
theorem add_ae {x' : X Ω q} {y' : X Ω r} (he : ⇑x =ᵐ[dx Ω] ⇑y)
    (he' : ⇑x' =ᵐ[dx Ω] ⇑y') : ⇑(x + x') =ᵐ[dx Ω] ⇑(y + y') := by
  filter_upwards [Lp.coeFn_add x x', Lp.coeFn_add y y', he, he'] with z hx hy hz hz'
  rw [hx, hy, Pi.add_apply, Pi.add_apply, hz, hz']

open VolterraSolve

/-- A common datum and two kernels preserving spatial equality suffice
to identify the iterates. Both Bochner integrals must exist at each step. -/
theorem term_ae {A : ℝ → ℝ → X Ω q →L[ℝ] X Ω q}
    {B : ℝ → ℝ → X Ω r →L[ℝ] X Ω r} {f : ℝ → X Ω q} {g : ℝ → X Ω r}
    (hq : 1 < q) (hr : 1 < r)
    (h0 : ∀ t : ℝ, 0 < t → ⇑(f t) =ᵐ[dx Ω] ⇑(g t))
    (hstep : ∀ t : ℝ, ∀ u ∈ Ioo 0 t, ∀ {x : X Ω q} {y : X Ω r},
      ⇑x =ᵐ[dx Ω] ⇑y → ⇑(A t u x) =ᵐ[dx Ω] ⇑(B t u y))
    (hA : ∀ t : ℝ, 0 < t → ∀ n, IntegrableOn (fun u => A t u (term A f n u)) (Ioo 0 t))
    (hB : ∀ t : ℝ, 0 < t → ∀ n, IntegrableOn (fun u => B t u (term B g n u)) (Ioo 0 t))
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ⇑(term A f n t) =ᵐ[dx Ω] ⇑(term B g n t) := by
  induction n generalizing t with
  | zero => exact h0 t ht
  | succ n ih =>
    exact setIntegral_ae hq hr measurableSet_Ioo (hA t ht n) (hB t ht n)
      (fun u hu => hstep t u hu (ih hu.1))

end Finn.VolterraCompare
