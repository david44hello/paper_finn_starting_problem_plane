-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Extension
public import Finn.FarSourceEnergy
public import Finn.RepresentationAnnular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.EnergyPoint
open Vorticity FarSource Extension

/-! Lemma 9. The two localized terms at energy exponents. The finite
history starts at time zero, so all drift comparisons use the original
starting speed and all source bounds use positive physical times. -/

/-- The annular history with the actual transport distance and only the
lags strictly between zero and the observation time. -/
def history (h : Speed) (t : ℝ) (n : ℕ) (b : ℝ → Scalar) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ τ in Ioo 0 t, ∫⁻ z, ENNReal.ofReal
    (Representation.kernel n τ (Representation.distance h t τ) (y-z)) * ‖b (t-τ) z‖ₑ

/-- Positive representation for the two pieces. Only the first derivatives
involve the forcing and the divergence primitive. -/
def FormulaAt (P : EnergyData) (q : Pieces) (ζ ρ : Scalar) (ψ : ℝ → Scalar)
    (B : Flow) (A : ℝ≥0∞) (t : ℝ) (y : Plane) : Prop :=
  ‖q.V₀ t y‖ₑ ≤ A * Representation.localized (q' ζ ρ P.z ψ t) y ∧
  ‖q.V₁ t y‖ₑ ≤ A * (
    (∑ i, history P.h t 2 (b₁' ζ ρ P.h P.z P.f ψ B i) y) +
    (∑ i, ∑ j, history P.h t 3 (b₂' ζ ρ P.z ψ i j) y))

/-- Spatial order as used in `Pieces.Pointwise`. -/
def Formula (P : EnergyData) (q : Pieces) (ζ ρ : Scalar) (ψ : ℝ → Scalar)
    (B : Flow) (A : ℝ≥0∞) : Prop :=
  ∀ᵐ y ∂dx far, ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), FormulaAt P q ζ ρ ψ B A t y

/-- Time order as given by an L² representation at almost every time. -/
def TimeFormula (P : EnergyData) (q : Pieces) (ζ ρ : Scalar) (ψ : ℝ → Scalar)
    (B : Flow) (A : ℝ≥0∞) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ∀ᵐ y ∂dx far, FormulaAt P q ζ ρ ψ B A t y

/-- The largest multiplier is from four terms of order three, each
costing eight after the shift. -/
def cost (S : ℝ≥0∞) : ℝ≥0∞ := 32 * (factor 1 2 * S)

variable {K : Set Plane} {P : EnergyData} {q : Pieces} {ζ ρ : Scalar}
  {ψ : ℝ → Scalar} {B : Flow} {S A M : ℝ≥0∞} {C t τ : ℝ} {y : Plane}

theorem cost_lt (hS : S < ⊤) : cost S < ⊤ := by
  have hf : factor 1 2 < ⊤ := factor_lt le_rfl one_le_two (by norm_num)
  unfold cost
  finiteness

/-- Annular L² version of the canceled kernel bound in Lemma 5. -/
theorem localized_le {f : Scalar} (hy : 2 ≤ radius y) (hf : Bound 2 f M) :
    Representation.localized f y ≤
      6 * (factor 1 2 * M) * ENNReal.ofReal ((radius y ^ 2)⁻¹) := by
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_right (hf.mass one_le_two) _)
  rw [← lintegral_const_mul'' _ hf.mem.aestronglyMeasurable.eNorm]
  refine lintegral_mono fun z => ?_
  by_cases hz : f z = 0
  · simp [hz]
  have hr := Representation.radial_bound hy (hf.support (subset_tsupport _ hz))
  refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal hr).trans_eq ?_) _
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- Compare the actual displacement to unit drift, then use the support
of the coefficient to separate the spatial kernel. -/
theorem slice_le {h : Speed} {f : Scalar} (j : ℕ) (hh : Start h)
    (hτ : τ ∈ Ioo 0 t) (hy : 2 ≤ radius y) (hf : Bound 2 f M) :
    (∫⁻ z, ENNReal.ofReal (Representation.kernel (2+j) τ
      (Representation.distance h t τ) (y-z)) * ‖f z‖ₑ) ≤
      ENNReal.ofReal (2 ^ (2+j)) * (factor 1 2 * M * annular j y τ) := by
  have hs : Representation.ShiftAt h t τ := by
    intro w
    simpa only [sub_sub_cancel, Representation.distance] using
      ShiftDrift.shift_start hh (sub_nonneg.mpr hτ.2.le) (sub_lt_self t hτ.1) w
  have hb : Representation.slice (2+j) τ y f univ ≤
      factor 1 2 * M * annular j y τ := by
    apply Representation.slice_sep
    · rw [dx, Measure.restrict_univ]
      exact hf.mem.aestronglyMeasurable
    · exact ae_of_all _ fun z hz =>
        Representation.annulus_separated hy (hf.support (subset_tsupport _ hz))
    rw [dx, Measure.restrict_univ]
    exact hf.mass one_le_two
  refine le_trans ?_ (mul_le_mul_right hb _)
  rw [Representation.slice, dx, Measure.restrict_univ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (ShiftDrift.inv_pow_le_of_shift hτ.1 (hs (y-z)) (2+j))) _

/-- Reflect the exceptional set of coefficient times for each fixed t.
The bounding profile is measurable up to a null set, so pulling out its
constant requires no time measurability of the primitive. -/
theorem history_le {b : ℝ → Scalar} (j : ℕ) (hp : P.Valid K)
    (ht : t ∈ Ioo 0 P.T) (hy : 2 ≤ radius y)
    (hb : ∀ᵐ s : ℝ, s ∈ Ioo 0 P.T → Bound 2 (b s) (S * profile K P s)) :
    history P.h t (2+j) b y ≤
      ENNReal.ofReal (2 ^ (2+j)) * (factor 1 2 * S) * causal (annular j y) (profile K P) t := by
  have hr := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving
  have hg : AEMeasurable (profile K P) volume :=
    (measurable_annulusNorm hp).add (measurable_forceNorm hp)
  have hm : AEMeasurable (fun τ => annular j y τ * profile K P (t-τ)) volume :=
    (measurable_annular j y).aemeasurable.mul (hg.comp_quasiMeasurePreserving hr)
  rw [history, causal, ← lintegral_const_mul'' _ hm.restrict]
  have hi : Ioo 0 t ⊆ Ioi (0:ℝ) := Ioo_subset_Ioi_self
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono_set volume hi) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (hr.ae hb)] with τ hτ h
  have hs : t-τ ∈ Ioo 0 P.T := ⟨sub_pos.mpr hτ.2, (sub_lt_self t hτ.1).trans ht.2⟩
  exact (slice_le j hp.2.1 hτ hy (h hs)).trans_eq (by ring)

private theorem causal_sum_le (g : ℝ → ℝ≥0∞) (t : ℝ) (y : Plane) :
    causal (annular 0 y) g t + causal (annular 1 y) g t ≤ causal (kernel y) g t := by
  simp only [causal, kernel, add_mul]
  exact le_lintegral_add _ _

/-- Collect the two orders before applying Young in time. The second
derivatives use only the velocity part of the profile. -/
theorem histories_le {c : Coefficients} (hc : EnergyBounds K P c S)
    (hp : P.Valid K) (ht : t ∈ Ioo 0 P.T) (hy : 2 ≤ radius y) :
    (∑ i, history P.h t 2 (c.first i) y) +
      (∑ i, ∑ j, history P.h t 3 (c.second i j) y) ≤
      cost S * causal (kernel y) (profile K P) t := by
  have h₁ :
      (∑ i, history P.h t 2 (c.first i) y) ≤
        8 * (factor 1 2 * S) * causal (annular 0 y) (profile K P) t := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      history_le (b := c.first i) 0 hp ht hy (hc.first.mono fun _ hs hi => hs hi i)).trans_eq ?_
    norm_num [Fin.sum_univ_two]
    ring
  have hb (i j : Fin 2) : ∀ᵐ s : ℝ, s ∈ Ioo 0 P.T →
      Bound 2 (c.second i j s) (S * profile K P s) :=
    ae_of_all _ fun s hs => ((hc.velocity s hs).second i j).weaken
      (mul_le_mul_right (show annulusNorm K P s ≤ profile K P s from le_self_add) S)
  have h₂ :
      (∑ i, ∑ j, history P.h t 3 (c.second i j) y) ≤
        cost S * causal (annular 1 y) (profile K P) t := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        history_le 1 hp ht hy (hb i j)).trans_eq ?_
    norm_num [Fin.sum_univ_two, cost]
    ring
  have h8 : 8 * (factor 1 2 * S) ≤ cost S :=
    mul_le_mul_left (by norm_num : (8:ℝ≥0∞) ≤ 32) _
  refine le_trans ?_ (mul_le_mul_right (causal_sum_le (profile K P) t y) (cost S))
  rw [mul_add]
  exact add_le_add (h₁.trans (mul_le_mul_left h8 _)) h₂

theorem FormulaAt.bound (hv : FormulaAt P q ζ ρ ψ B A t y)
    (hc : EnergyBounds K P (coefficients ζ ρ P.h P.z P.f ψ B) S)
    (hp : P.Valid K) (ht : t ∈ Ioo 0 P.T) (hy : 2 ≤ radius y)
    (hd : A * cost S ≤ ENNReal.ofReal C) :
    ‖q.V₀ t y‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal ((radius y ^ 2)⁻¹) * annulusNorm K P t ∧
    ‖q.V₁ t y‖ₑ ≤ ENNReal.ofReal C * causal (kernel y) (profile K P) t := by
  constructor
  · have h6 : 6 * (factor 1 2 * S) ≤ cost S :=
      mul_le_mul_left (by norm_num : (6:ℝ≥0∞) ≤ 32) _
    refine hv.1.trans ((mul_le_mul_right (localized_le hy (hc.velocity t ht).error) A).trans ?_)
    refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left
      ((mul_le_mul_right h6 A).trans hd) _) _)
    exact le_of_eq (by ring)
  refine hv.2.trans ((mul_le_mul_right (histories_le hc hp ht hy) A).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_left hd _

/-- The pointwise input to Lemma 9 for any real constant dominating the
product of the representation constant and the annular cost. -/
theorem Formula.bound (hr : Formula P q ζ ρ ψ B A)
    (hs : System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 S)
    (hK : Body K) (hp : P.Valid K) (hd : A * cost S ≤ ENNReal.ofReal C) :
    q.Pointwise K P C := by
  have hfar : MeasurableSet far := measurableSet_le measurable_const continuous_radius.measurable
  filter_upwards [hr, ae_restrict_mem hfar] with y h hy
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t hv ht
  exact hv.bound (hs.energy hK hp) hp ht hy hd

/-- A uniform real constant, depending only on the source and kernel bounds. -/
theorem Formula.pointwise (hr : Formula P q ζ ρ ψ B A)
    (hs : System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 S)
    (hK : Body K) (hp : P.Valid K) (hS : S < ⊤) (hA : A < ⊤) :
    q.Pointwise K P (A * cost S).toReal :=
  hr.bound hs hK hp (ENNReal.ofReal_toReal (ENNReal.mul_lt_top hA (cost_lt hS)).ne).symm.le

/-- A strict superlevel set of the annular supremum is the projection
of an open condition intersected with the closed separation constraints.
This intersection is locally closed and σ-compact, so its projection is
measurable even though the supremum ranges over uncountably many z. -/
theorem measurable_annular_joint (j : ℕ) : Measurable (Function.uncurry (annular j)) := by
  let D : Set ((Plane × ℝ) × Plane) :=
    {x | radius x.2 ≤ 2 ∧ 1/2 ≤ radius (x.1.1 - x.2)}
  let f := fun x : (Plane × ℝ) × Plane =>
    ENNReal.ofReal ((bracket (x.1.1 - x.2) x.1.2 ^ (2+j))⁻¹)
  have hD : IsClosed D :=
    (isClosed_le (continuous_radius.comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_const (continuous_radius.comp
        ((continuous_fst.comp continuous_fst).sub continuous_snd)))
  have hf : LowerSemicontinuous f := by
    intro x
    by_cases h : bracket (x.1.1 - x.2) x.1.2 ^ (2+j) = 0
    · intro b hb
      simp [f, h] at hb
    have hc : ContinuousAt (fun u : (Plane × ℝ) × Plane =>
        bracket (u.1.1 - u.2) u.1.2 ^ (2+j)) x := by
      unfold bracket radius
      fun_prop
    exact (ENNReal.continuous_ofReal.continuousAt.comp' (hc.inv₀ h)).lowerSemicontinuousAt
  refine measurable_of_Ioi fun a => ?_
  have hloc := hD.isLocallyClosed.inter (hf.isOpen_preimage a).isLocallyClosed
  let _ := hloc.locallyCompactSpace
  have hσ : IsSigmaCompact (D ∩ f ⁻¹' Ioi a) :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have he : Function.uncurry (annular j) ⁻¹' Ioi a = Prod.fst '' (D ∩ f ⁻¹' Ioi a) := by
    ext p
    simp only [mem_preimage, mem_Ioi, Function.uncurry, annular, lt_iSup_iff]
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(p,z), ⟨hz,h⟩, rfl⟩
    rintro ⟨⟨p,z⟩, ⟨hz,h⟩, rfl⟩
    exact ⟨z,hz,h⟩
  obtain ⟨s, hs, heq⟩ := hσ.image continuous_fst
  rw [he, ← heq]
  exact MeasurableSet.iUnion fun n => (hs n).measurableSet

theorem measurable_causal_kernel {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g volume) :
    Measurable (fun x : ℝ × Plane => causal (kernel x.2) g x.1) := by
  have he (x : ℝ × Plane) : causal (kernel x.2) g x.1 = causal (kernel x.2) (hg.mk g) x.1 := by
    have ha := (volume.measurePreserving_sub_left x.1).quasiMeasurePreserving.ae hg.ae_eq_mk
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ha] with τ hτ using congrArg (kernel x.2 τ * ·) hτ
  simp_rw [he]
  have hk : Measurable (Function.uncurry kernel) :=
    (measurable_annular_joint 0).add (measurable_annular_joint 1)
  have hm : Measurable fun w : (ℝ × Plane) × ℝ =>
      kernel w.1.2 w.2 * hg.mk g (w.1.1 - w.2) :=
    (hk.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (hg.measurable_mk.comp ((measurable_fst.comp measurable_fst).sub measurable_snd))
  exact hm.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))

/-- The L² representation may have an exceptional set of spatial points
depending on t. Swap the quantifiers only after bounding the histories,
when both majorants have measurable representatives. -/
theorem TimeFormula.bound (hr : TimeFormula P q ζ ρ ψ B A)
    (hs : System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 S)
    (hK : Body K) (hp : P.Valid K)
    (hm₀ : Measurable (Function.uncurry q.V₀)) (hm₁ : Measurable (Function.uncurry q.V₁))
    (hd : A * cost S ≤ ENNReal.ofReal C) : q.Pointwise K P C := by
  have : SFinite (dx far) := by unfold dx; infer_instance
  have hfar : MeasurableSet far := measurableSet_le measurable_const continuous_radius.measurable
  have ha := measurable_annulusNorm hp
  have hg : AEMeasurable (profile K P) volume := ha.add (measurable_forceNorm hp)
  let p := fun (t : ℝ) (y : Plane) =>
    ‖q.V₀ t y‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal ((radius y ^ 2)⁻¹) *
      ha.mk (annulusNorm K P) t ∧
    ‖q.V₁ t y‖ₑ ≤ ENNReal.ofReal C * causal (kernel y) (profile K P) t
  have hm : MeasurableSet {x : ℝ × Plane | p x.1 x.2} := by
    have hmR : Measurable (fun x : ℝ × Plane =>
        ENNReal.ofReal C * ENNReal.ofReal ((radius x.2 ^ 2)⁻¹)) := by
      unfold radius
      fun_prop
    exact (measurableSet_le hm₀.eNorm (hmR.mul (ha.measurable_mk.comp measurable_fst))).inter
      (measurableSet_le hm₁.eNorm (measurable_const.mul (measurable_causal_kernel hg)))
  have he : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), annulusNorm K P t = ha.mk (annulusNorm K P) t :=
    ae_restrict_of_ae ha.ae_eq_mk
  have hb : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ∀ᵐ y ∂dx far, p t y := by
    filter_upwards [hr, ae_restrict_mem measurableSet_Ioo, he] with t h ht het
    filter_upwards [h, ae_restrict_mem hfar] with y hv hy
    unfold p
    rw [← het]
    exact hv.bound (hs.energy hK hp) hp ht hy hd
  filter_upwards [(Measure.ae_ae_comm (p := p) hm).mp hb] with y h
  filter_upwards [h, he] with t hv het
  rw [het]
  exact hv

theorem TimeFormula.pointwise (hr : TimeFormula P q ζ ρ ψ B A)
    (hs : System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 S)
    (hK : Body K) (hp : P.Valid K)
    (hm₀ : Measurable (Function.uncurry q.V₀)) (hm₁ : Measurable (Function.uncurry q.V₁))
    (hS : S < ⊤) (hA : A < ⊤) : q.Pointwise K P (A * cost S).toReal :=
  hr.bound hs hK hp hm₀ hm₁
    (ENNReal.ofReal_toReal (ENNReal.mul_lt_top hA (cost_lt hS)).ne).symm.le

end Finn.EnergyPoint
