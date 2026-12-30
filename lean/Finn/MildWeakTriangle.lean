-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! Forward time t is Lebesgue, source time r can be Stieltjes.
The diagonal is removed explicitly. Measurability in r at fixed t and
continuity in t at fixed r suffice on the open triangle. -/

variable {s b : ℝ} {μ : Measure ℝ} {f : ℝ → ℝ → ℝ}

private theorem sample (ν ρ : Measure ℝ) [SFinite ρ] (a : SimpleFunc ℝ ℝ)
    (hf : ∀ t, AEStronglyMeasurable (f t) ρ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => f (a p.1) p.2) (ν.prod ρ) := by
  have hm : StronglyMeasurable (fun p : ↥a.range × ℝ => (hf p.1).mk _ p.2) :=
    stronglyMeasurable_uncurry_of_countable (ι := a.range) fun i => (hf i).stronglyMeasurable_mk
  have he : ∀ᵐ r ∂ρ, ∀ i : ↥a.range, f i r = (hf i).mk _ r :=
    ae_all_iff.mpr fun i => (hf i).ae_eq_mk
  let A : ℝ × ℝ → ↥a.range × ℝ := fun p => (⟨a p.1, a.mem_range_self _⟩, p.2)
  have hA : Measurable A := ((a.measurable.comp measurable_fst).subtype_mk).prodMk measurable_snd
  refine (hm.comp_measurable hA).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae he] with p hp
  exact (hp (A p).1).symm

private theorem left_inter {t : ℝ} (ht : t ∈ Ioo s b) : Iio t ∩ Ioo s b = Ioo s t := by
  rw [inter_comm, Ioo_inter_Iio, min_eq_right ht.2.le]

private theorem right_inter {r : ℝ} (hr : r ∈ Ioo s b) : Ioi r ∩ Ioo s b = Ioo r b := by
  ext t
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hr.1.trans h.1,h.2⟩⟩

private def cut (f : ℝ → ℝ → ℝ) (t r : ℝ) := if r < t then f t r else 0

private theorem measurable_cut [SFinite μ]
    (hi : ∀ t ∈ Ioo s b, IntegrableOn (f t) (Ioo s t) μ)
    (hc : ∀ᵐ r ∂μ.restrict (Ioo s b), ContinuousOn (fun t => f t r) (Ioo r b)) :
    AEStronglyMeasurable (Function.uncurry (cut f))
      ((volume.restrict (Ioo s b)).prod (μ.restrict (Ioo s b))) := by
  let ρ := μ.restrict (Ioo s b)
  let ν := volume.restrict (Ioo s b)
  let g := fun t => if t ∈ Ioo s b then cut f t else 0
  have hg (t : ℝ) : AEStronglyMeasurable (g t) ρ := by
    by_cases ht : t ∈ Ioo s b
    · dsimp only [g]
      rw [ite_eq_left ht]
      suffices Integrable ((Iio t).indicator (f t)) ρ from this.aestronglyMeasurable
      rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn, show ρ = _ from rfl,
        Measure.restrict_restrict measurableSet_Iio, left_inter ht]
      exact hi t ht
    · simp only [g, ite_eq_right ht]
      exact aestronglyMeasurable_const
  have H : StronglyMeasurable (id : ℝ → ℝ) := stronglyMeasurable_id
  let U := fun (n : ℕ) (p : ℝ × ℝ) =>
    {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q => g (H.approx n q.1) q.2) p
  have hm (n : ℕ) : AEStronglyMeasurable (U n) (ν.prod ρ) :=
    (sample ν ρ (H.approx n) hg).indicator (measurableSet_lt measurable_snd measurable_fst)
  refine aestronglyMeasurable_of_tendsto_ae atTop hm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo),
    Measure.quasiMeasurePreserving_snd.ae hc] with p hp hr
  change p.1 ∈ Ioo s b at hp
  by_cases h : p.2 < p.1
  · have ht : Tendsto (fun n => H.approx n p.1) atTop (𝓝 p.1) := H.tendsto_approx p.1
    have hc' := (hr.continuousAt (isOpen_Ioo.mem_nhds ⟨h,hp.2⟩)).tendsto
    simp only [Function.uncurry, cut, ite_eq_left h]
    refine (hc'.comp ht).congr' ?_
    filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds hp),
      ht.eventually (lt_mem_nhds h)] with n hn hn'
    simp [U,g,cut,h,hn,hn']
  · simp [U,Function.uncurry,cut,h]

/-- Fubini for either term of the tested mild identity. The absolute bound
is on the source-time integral, the direction supplied by window estimates. -/
theorem triangle [SFinite μ] {C : ℝ≥0∞} (hC : C < ⊤)
    (hi : ∀ t ∈ Ioo s b, IntegrableOn (f t) (Ioo s t) μ)
    (hb : ∀ t ∈ Ioo s b, (∫⁻ r in Ioo s t, ‖f t r‖ₑ ∂μ) ≤ C)
    (hc : ∀ᵐ r ∂μ.restrict (Ioo s b), ContinuousOn (fun t => f t r) (Ioo r b)) :
    IntegrableOn (fun t => ∫ r in Ioo s t, f t r ∂μ) (Ioo s b) ∧
    (∫ t in Ioo s b, ∫ r in Ioo s t, f t r ∂μ) =
      ∫ r in Ioo s b, ∫ t in Ioo r b, f t r ∂volume ∂μ := by
  have hm := measurable_cut hi hc
  have hF : Integrable (Function.uncurry (cut f))
      ((volume.restrict (Ioo s b)).prod (μ.restrict (Ioo s b))) := by
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
    refine (lintegral_mono_ae (g := fun _ => C) ?_).trans_lt ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      change (∫⁻ r in Ioo s b, ‖(Iio t).indicator (f t) r‖ₑ ∂μ) ≤ C
      simp only [eNorm_indicator_eq_indicator_eNorm]
      rw [setLIntegral_indicator measurableSet_Iio, left_inter ht]
      exact hb t ht
    · rw [setLIntegral_const, Real.volume_Ioo]
      finiteness
  have he : (fun t => ∫ r in Ioo s b, cut f t r ∂μ) =ᵐ[volume.restrict (Ioo s b)]
      (fun t => ∫ r in Ioo s t, f t r ∂μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change (∫ r in Ioo s b, (Iio t).indicator (f t) r ∂μ) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      left_inter ht]
  refine ⟨hF.integral_prod_left.congr he, ?_⟩
  rw [← integral_congr_ae he, integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  change (∫ t in Ioo s b, (Ioi r).indicator (fun t => f t r) t) = _
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    right_inter hr]

end Finn.MildWeak
