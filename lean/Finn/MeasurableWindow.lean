-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.MeasurableWindow

/-- Lebesgue measurable speeds with the pointwise bounds of Lemma 2. -/
def Bounded (h : Speed) : Prop := AEMeasurable h volume ∧ ∀ t, h t ∈ Icc (0 : ℝ) 1

/-- Choose within the unit interval everywhere, preserving Borel inputs exactly. -/
theorem exists_rep (h : Speed) :
    ∃ g : Speed, MeasurableSpeed g ∧ (Bounded h → g =ᵐ[volume] h) ∧
      (MeasurableSpeed h → g = h) := by
  by_cases hm : MeasurableSpeed h
  · exact ⟨h, hm, fun _ => EventuallyEq.rfl, fun _ => rfl⟩
  by_cases hb : Bounded h
  · obtain ⟨g, hg, hr, he⟩ := hb.1.exists_ae_eq_range_subset
      (Eventually.of_forall hb.2) ⟨h 0, hb.2 0⟩
    exact ⟨g, ⟨hg, fun t => hr (mem_range_self t)⟩, fun _ => he.symm, fun h' => (hm h').elim⟩
  exact ⟨fun _ => 0, ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩,
    fun h' => (hb h').elim, fun h' => (hm h').elim⟩

/-- A Borel representative, fixed pointwise on Borel speeds in the unit interval. -/
def rep (h : Speed) : Speed := (exists_rep h).choose

theorem rep_measurable (h : Speed) : MeasurableSpeed (rep h) :=
  (exists_rep h).choose_spec.1

theorem rep_ae_eq {h : Speed} (hh : Bounded h) : rep h =ᵐ[volume] h :=
  (exists_rep h).choose_spec.2.1 hh

@[simp] theorem rep_eq {h : Speed} (hh : MeasurableSpeed h) : rep h = h :=
  (exists_rep h).choose_spec.2.2 hh

/-- Use the same representative in all four operators. -/
def extended (T : Evolution) : Evolution where
  forward a h := T.forward a (rep h)
  adjoint a h := T.adjoint a (rep h)
  projected a h := T.projected a (rep h)
  divergence a h := T.divergence a (rep h)

theorem extended_eq (T : Evolution) (a : ℝ) {h : Speed} (hh : MeasurableSpeed h) :
    (extended T).forward a h = T.forward a h ∧
    (extended T).adjoint a h = T.adjoint a h ∧
    (extended T).projected a h = T.projected a h ∧
    (extended T).divergence a h = T.divergence a h := by
  simp [extended, rep_eq hh]

/-- Lemma 2 for Lebesgue measurable speeds, including the endpoint at infinity. -/
def Estimates (K : Set Plane) (T : Evolution) : Prop :=
  ∀ k : ℝ, 0 < k → ∀ q : ℝ, 1 < q → ∀ r : ℝ≥0∞, ENNReal.ofReal q ≤ r →
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, Bounded h →
    ∀ s t : ℝ, t-s ∈ Ioc 0 k →
    let Ω := exterior K a
    (∀ f : Field, MemLp f (ENNReal.ofReal q) (dx Ω) → Solenoidal Ω f →
      eLpNorm (T.forward a h t s f) r (dx Ω) ≤
        ENNReal.ofReal (C * decay (t-s) q r 0) * eLpNorm f (ENNReal.ofReal q) (dx Ω) ∧
      eLpNorm (T.adjoint a h t s f) r (dx Ω) ≤
        ENNReal.ofReal (C * decay (t-s) q r 0) * eLpNorm f (ENNReal.ofReal q) (dx Ω)) ∧
    (2 ≤ q → ∀ F : Force, MemLp F (ENNReal.ofReal q) (dx Ω) →
      eLpNorm (T.divergence a h t s F) r (dx Ω) ≤
        ENNReal.ofReal (C * decay (t-s) q r (1/2)) * tensorNorm Ω F (ENNReal.ofReal q))

/-- The constants are exactly those supplied by the Borel window estimates. -/
theorem extend {K : Set Plane} {T : Evolution} (hw : Window K T) : Estimates K (extended T) := by
  intro k hk q hq r hr
  obtain ⟨C, hC, h⟩ := hw k hk q hq r hr
  exact ⟨C, hC, fun a ha d _ => h a ha (rep d) (rep_measurable d)⟩

/-- Changing the speed on a null set of times preserves both integrability
and the value of the tested space-time integral. -/
theorem momentum_congr {Ω : Set Plane} {I : Set ℝ} {g h : Speed} {v : Flow} {F : Stress}
    (he : g =ᵐ[volume] h) : Momentum Ω I g v F ↔ Momentum Ω I h v F := by
  have congr_terms {f₁ f₂ : ℝ × Plane → ℝ} (hf : f₁ =ᵐ[volume.prod (dx Ω)] f₂) :
      (Integrable f₁ (volume.prod (dx Ω)) ∧ (∫ p, f₁ p ∂volume.prod (dx Ω)) = 0) ↔
      (Integrable f₂ (volume.prod (dx Ω)) ∧ (∫ p, f₂ p ∂volume.prod (dx Ω)) = 0) := by
    rw [integrable_congr hf, integral_congr_ae hf]
  unfold Momentum
  refine forall_congr' fun φ => forall_congr' fun _ => congr_terms ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
  change g p.1 = h p.1 at hp
  simp only [hp]

theorem momentum_iff {Ω : Set Plane} {I : Set ℝ} {h : Speed} {v : Flow} {F : Stress}
    (hh : Bounded h) : Momentum Ω I (rep h) v F ↔ Momentum Ω I h v F :=
  momentum_congr (rep_ae_eq hh)

end Finn.MeasurableWindow
