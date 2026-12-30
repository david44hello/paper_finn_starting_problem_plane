-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildBalance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! Restriction, translation and reflection of energy fields. Translation
of the equation uses only tests supported in the given open interval. -/

variable {Ω : Set Plane} {s t k : ℝ} {z b φ : Flow} {F G : Stress} {h : Speed}

def OnInterval (Ω : Set Plane) (s t : ℝ) (h : Speed) (z b : Flow) (F : Stress) : Prop :=
  ∀ φ, Test Ω (Ioo s t) φ →
    Integrable (density h z b F φ) (volume.prod (dx Ω)) ∧
    (∫ p, density h z b F φ p ∂volume.prod (dx Ω)) = 0

theorem translate_measure (s t : ℝ) :
    MeasurePreserving (fun u => u+s) (volume.restrict (Ioo 0 (t-s)))
      (volume.restrict (Ioo s t)) := by
  have he : (fun u => u+s) ⁻¹' Ioo s t = Ioo 0 (t-s) := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [← he]
  exact (measurePreserving_add_right volume s).restrict_preimage measurableSet_Ioo

theorem reflect_measure (k : ℝ) :
    MeasurePreserving (fun u => k-u) (volume.restrict (Ioo 0 k))
      (volume.restrict (Ioo 0 k)) := by
  have he : (fun u => k-u) ⁻¹' Ioo 0 k = Ioo 0 k := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  simpa only [he] using
    (volume.measurePreserving_sub_left k).restrict_preimage (measurableSet_Ioo (a := 0) (b := k))

theorem lag_measure (s t : ℝ) :
    MeasurePreserving (fun u => t-u) (volume.restrict (Ioo s t))
      (volume.restrict (Ioo 0 (t-s))) := by
  have he : (fun u => t-u) ⁻¹' Ioo 0 (t-s) = Ioo s t := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [← he]
  exact (volume.measurePreserving_sub_left t).restrict_preimage measurableSet_Ioo

theorem time_mono (Ω : Set Plane) (hs : 0 ≤ s) (t : ℝ) :
    (volume.restrict (Ioo s t)).prod (dx Ω) ≤ cylinder Ω t := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact Measure.prod_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo_left hs)) le_rfl

theorem translate_mem {E : Type} [NormedAddCommGroup E] {f : ℝ → Plane → E}
    (hs : 0 ≤ s) (hf : MemLp (Function.uncurry f) 2 (cylinder Ω t)) :
    MemLp (Function.uncurry (fun u => f (u+s))) 2 (cylinder Ω (t-s)) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (hf.mono_measure (time_mono Ω hs t)).comp_measurePreserving
    ((translate_measure s t).prod (MeasurePreserving.id (dx Ω)))

theorem retime {f : ℝ → ℝ} (hs : 0 ≤ s) (hz : Admissible Ω t z G)
    (hf : Continuous f) (hm : MapsTo f (Icc 0 k) (Icc 0 t))
    (hp : MeasurePreserving f (volume.restrict (Ioo 0 k)) (volume.restrict (Ioo s t))) :
    Admissible Ω k (z ∘ f) (G ∘ f) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hprod := hp.prod (MeasurePreserving.id (dx Ω))
  refine ⟨(hz.meas.mono_measure (time_mono Ω hs t)).comp_measurePreserving hprod,
    lt_of_le_of_lt ?_ hz.bounded,
    (hz.grad.mono_measure (time_mono Ω hs t)).comp_measurePreserving hprod,
    hp.quasiMeasurePreserving.ae (ae_mono
      (Measure.restrict_mono_set _ (Ioo_subset_Ioo_left hs)) hz.trace),
    fun _ hu => hz.sol _ (hm hu), fun v hv => (hz.weak v hv).comp hf.continuousOn hm⟩
  exact iSup₂_le fun _ hu => le_biSup (fun u => eLpNorm (z u) 2 (dx Ω)) (hm hu)

theorem translate_admissible (hs : 0 ≤ s) (hz : Admissible Ω t z G) :
    Admissible Ω (t-s) (fun u => z (u+s)) (fun u => G (u+s)) := by
  refine retime hs hz (continuous_id.add continuous_const) ?_ (translate_measure s t)
  rintro u ⟨hu,hu'⟩
  exact ⟨add_nonneg hu hs, le_sub_iff_add_le.mp hu'⟩

theorem reflect_admissible (hz : Admissible Ω k z G) :
    Admissible Ω k (fun u => z (k-u)) (fun u => G (k-u)) := by
  refine retime le_rfl hz (continuous_const.sub continuous_id) ?_ (reflect_measure k)
  rintro u ⟨hu,hu'⟩
  exact ⟨sub_nonneg.mpr hu', sub_le_self _ hu⟩

theorem retime_test {I J : Set ℝ} (e : ℝ ≃ₜ ℝ) (he : ContDiff ℝ ∞ e)
    (hI : ∀ u, e u ∈ I → u ∈ J) (hφ : Test Ω I φ) : Test Ω J (φ ∘ e) := by
  let f := e.prodCongr (Homeomorph.refl Plane)
  refine ⟨hφ.1.comp ((he.comp contDiff_fst).prodMk contDiff_snd),
    hφ.2.1.comp_homeomorph f, ?_, fun _ _ => hφ.2.2.2 _ _⟩
  have hs : tsupport (Function.uncurry (φ ∘ e)) ⊆ f ⁻¹' tsupport (Function.uncurry φ) :=
    closure_minimal (fun _ h => subset_tsupport _ h) ((isClosed_tsupport _).preimage f.continuous)
  intro p hp
  have hm := hφ.2.2.1 (hs hp)
  exact ⟨hI _ hm.1, hm.2⟩

theorem retime_zero (e : ℝ ≃ₜ ℝ) (he : MeasurePreserving e volume volume)
    {f : ℝ × Plane → ℝ} (hf : Integrable f (volume.prod (dx Ω)))
    (hz : (∫ p, f p ∂volume.prod (dx Ω)) = 0) :
    Integrable (fun p : ℝ × Plane => f (e p.1,p.2)) (volume.prod (dx Ω)) ∧
    (∫ p : ℝ × Plane, f (e p.1,p.2) ∂volume.prod (dx Ω)) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h := he.prod (MeasurePreserving.id (dx Ω))
  exact ⟨h.integrable_comp_of_integrable hf,
    (h.integral_comp (e.prodCongr (Homeomorph.refl Plane)).isClosedEmbedding.measurableEmbedding
      f).trans hz⟩

theorem translate_forced (hz : OnInterval Ω s t h z b F) :
    Forced Ω (t-s) (fun u => h (u+s)) (fun u => z (u+s)) (fun u => b (u+s))
      (fun u => F (u+s)) := by
  intro φ hφ
  have htest : Test Ω (Ioo s t) (fun u => φ (u-s)) := by
    refine retime_test (Homeomorph.subRight s) (contDiff_id.sub contDiff_const) ?_ hφ
    intro u hu
    change u-s ∈ Ioo 0 (t-s) at hu
    exact ⟨sub_pos.mp hu.1, (sub_lt_sub_iff_right s).mp hu.2⟩
  obtain ⟨hi,he⟩ := hz _ htest
  have h0 := retime_zero (Homeomorph.addRight s) (measurePreserving_add_right volume s) hi he
  change Integrable (fun p : ℝ × Plane => density h z b F (fun u => φ (u-s)) (p.1+s,p.2))
    (volume.prod (dx Ω)) ∧
    (∫ p : ℝ × Plane, density h z b F (fun u => φ (u-s)) (p.1+s,p.2)
      ∂volume.prod (dx Ω)) = 0 at h0
  have hd (x : ℝ) (y : Plane) : deriv (fun r => φ (r-s) y) (x+s) =
      deriv (fun r => φ r y) x := by
    rw [deriv_comp_sub_const (f := fun r => φ r y), add_sub_cancel_right]
  unfold density
  simpa only [density, hd, add_sub_cancel_right] using h0

end Finn.DualMild
