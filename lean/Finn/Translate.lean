-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Entire
public import Finn.ScaleProof
public import Finn.Difference

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn.Translate

/-! Time translation of the mild equation on the whole line with constant drive. -/

/-- Only the three maps in the mild equation at positive time lags are needed. -/
structure Autonomous (K : Set Plane) (T : Evolution) (a : ℝ) : Prop where
  forward : ∀ t s d : ℝ, s < t → ∀ u, MemLp u 4 (dx (exterior K a)) →
    Solenoidal (exterior K a) u → T.forward a unitDrive (t+d) (s+d) u =ᵐ[dx (exterior K a)]
      T.forward a unitDrive t s u
  projected : ∀ t s d : ℝ, s < t → ∀ u, MemLp u 2 (dx (exterior K a)) →
    T.projected a unitDrive (t+d) (s+d) u =ᵐ[dx (exterior K a)] T.projected a unitDrive t s u
  divergence : ∀ t s d : ℝ, s < t → ∀ F, MemLp F 2 (dx (exterior K a)) →
    T.divergence a unitDrive (t+d) (s+d) F =ᵐ[dx (exterior K a)] T.divergence a unitDrive t s F

theorem unitDrive_apply (t : ℝ) : unitDrive t = 1 := rfl

theorem unitDrive_measure : unitDrive.measure = 0 :=
  StieltjesFunction.measure_const (R := ℝ) 1

private theorem shift_measurable {A : Type*} [TopologicalSpace A]
    {w : ℝ → Plane → A} {Ω : Set Plane}
    (hw : AEStronglyMeasurable (Function.uncurry w) ((volume.restrict univ).prod (dx Ω)))
    (d : ℝ) :
    AEStronglyMeasurable (Function.uncurry (fun t => w (t + d)))
      ((volume.restrict univ).prod (dx Ω)) := by
  rw [Measure.restrict_univ] at hw ⊢
  unfold dx at hw ⊢
  exact hw.comp_measurePreserving
    ((measurePreserving_add_right volume d).prod (MeasurePreserving.id (volume.restrict Ω)))

private theorem shift_sup (f : ℝ → ℝ≥0∞) (d : ℝ) :
    (⨆ t ∈ (univ : Set ℝ), f (t + d)) = ⨆ t ∈ (univ : Set ℝ), f t := by
  simp only [mem_univ, iSup_pos]
  exact (Equiv.addRight d).surjective.iSup_comp f

/-- Change variables in the scalar pairing, preserving its integrability.
Equality of the integrands is needed only inside the open time interval. -/
private theorem shift_integral {s t d : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (s + d) (t + d))) (g : ℝ → ℝ)
    (h : EqOn g (fun r => f (r + d)) (Ioo s t)) :
    IntegrableOn g (Ioo s t) ∧
      (∫ r in Ioo s t, g r) = ∫ r in Ioo (s + d) (t + d), f r := by
  have hp := measurePreserving_add_right volume d
  have he := measurableEmbedding_addRight d
  rw [← image_add_const_Ioo, hp.integrableOn_image he] at hf
  refine ⟨hf.congr_fun h.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo h, ← image_add_const_Ioo,
    hp.setIntegral_image_emb he]

variable {K : Set Plane} {T : Evolution} {E : Field} {a l : ℝ} {v : Flow} {F : Stress}

theorem duhamel (hT : Autonomous K T a) (hE : Lift E)
    (hp : (whole a unitDrive v F l).Solution K T E)
    (hm : ∀ r, MemLp (F r) 2 (dx (exterior K a))) (d : ℝ) :
    (whole a unitDrive (fun t => v (t + d)) (fun t => F (t + d)) l).Duhamel K T E := by
  intro s _ t _ hst φ hφ L f g
  let Q := whole a unitDrive v F l
  have hD : Q.Duhamel K T E := hp.2.2.2.2.2.2.2.2
  obtain ⟨hf, _, heq⟩ := hD (s + d) (mem_univ _) (t + d) (mem_univ _)
    (add_lt_add_left hst d) φ hφ
  have hfw := hT.forward t s d hst (Q.z E (s+d))
    (Tested.z_memLp hE hp (mem_univ _)) (hp.2.2.2.2.2.1 _ (mem_univ _))
  obtain ⟨hi,hint⟩ := shift_integral hf f (by
    intro r hr
    have hproject := hT.projected t r d hr.2 (Weak.source Q E (r+d))
      ((Tested.source_memLp hE Q (r+d)).restrict _)
    have hdiv := hT.divergence t r d hr.2 (F (r+d)) (hm _)
    exact (pairing_congr φ (hdiv.add hproject)).symm)
  refine ⟨hi, ?_, ?_⟩
  · simp [whole, unitDrive_measure, IntegrableOn]
  · rw [hint]
    have hforward := pairing_congr φ hfw
    simp only [Q,whole,unitDrive_measure,Measure.restrict_zero,integral_zero_measure,add_zero] at heq
    simp only [Q,whole] at hforward
    rw [hforward] at heq
    simp only [L, Q, whole, unitDrive_measure, Measure.restrict_zero, integral_zero_measure, add_zero]
    exact heq

/-- Translate velocity and stress together, keeping the body, lift, drive
and boundary amplitude fixed. -/
theorem solution (hT : Autonomous K T a) (hE : Lift E)
    (hm : ∀ r, MemLp (F r) 2 (dx (exterior K a)))
    (h : (whole a unitDrive v F l).Solution K T E) (d : ℝ) :
    (whole a unitDrive (fun t => v (t + d)) (fun t => F (t + d)) l).Solution K T E := by
  have hD := duhamel hT hE h hm d
  obtain ⟨ha, hl, _, hv, hF, hsol, h4, hZ, _⟩ := h
  refine ⟨ha, hl, ⟨Or.inl rfl, Or.inl fun _ => rfl⟩,
    shift_measurable hv d, shift_measurable hF d, fun t _ => hsol (t + d) (mem_univ _),
    ?_, ?_, hD⟩
  · exact lt_of_eq_of_lt (shift_sup (fun t => eLpNorm (v t) 4 (dx (exterior K a))) d) h4
  · exact lt_of_eq_of_lt (shift_sup (fun t => sizeZ (exterior K a) (F t)) d) hZ

/-- For the nonlinear stress, simultaneous translation is simply the
negative tensor product of the translated velocity with itself. -/
theorem translationLaw (hE : Lift E) (hT : ∀ a ∈ Ioc (0 : ℝ) (1/4), Autonomous K T a) :
    TranslationLaw K T E := by
  rintro a v ⟨h, hm⟩ d
  have hstress (r : ℝ) : MemLp (negativeProduct v v r) 2 (dx (exterior K a)) :=
    Difference.stress_memLp (u := v r) (Tested.velocity_memLp (P := whole a unitDrive v
      (negativeProduct v v) 1) h (t := r) (mem_univ _))
  refine ⟨?_, fun t => hm (t+d)⟩
  exact solution (F := negativeProduct v v) (v := v) (l := 1) (hT a h.1) hE hstress h d

end Finn.Translate
