-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ProbeSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

variable {a s u δ : ℝ} {h : Speed} {f : Field}

/-- A single constant controls the L⁴ norm and two L² derivatives once
the time delay stays away from zero. No regularity of the extension
through the obstacle is asserted. -/
theorem lag_bound (A : Operators K T P) (hδ : 0 < δ) (hD : D < ⊤) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h →
    ∀ s u, u-s ∈ Icc δ 1 → ∀ f, Datum (exterior K a) f →
    eLpNorm f 2 (dx (exterior K a)) ≤ D → W ⊆ exterior K a → IsOpen W →
    let v := (exterior K a).indicator (T.forward a h u s f)
    MemLp v 4 volume ∧ eLpNorm v 4 volume ≤ M ∧ ContDiffOn ℝ 1 v W ∧
      ∀ i, eLpNorm (Dx i v) 2 (dx W) ≤ M := by
  obtain ⟨C,hC,h₄⟩ := A.window 1 one_pos 2 (by norm_num) 4 (by norm_num)
  obtain ⟨L,hL,h₂⟩ := Window.diagonal_gradient A.weighted
    (Window.duhamelLow A.stokes A.helmholtz A.compose A.weighted A.formulas)
    false one_pos (by norm_num : (1:ℝ) < 2) le_rfl
  let M := max (ENNReal.ofReal (C * δ ^ (-(1/4):ℝ)) * D)
    (ENNReal.ofReal (L * δ ^ (-(1/2):ℝ)) * D)
  have hM : M < ⊤ := max_lt (by finiteness) (by finiteness)
  refine ⟨M,hM,?_⟩
  intro a ha h hh s u ht f hf hnorm hw ho v
  have hτ : u-s ∈ Ioc (0:ℝ) 1 := ⟨hδ.trans_le ht.1, ht.2⟩
  have h₄' := (h₄ a ha h hh s u hτ).1 f
  rw [ENNReal.ofReal_ofNat] at h₄'
  have hs := A.smooth ha hh hf s hτ.1
  rw [sub_add_cancel] at hs
  have hm := Tested.measurable_exterior A.body a
  have hv : eLpNorm v 4 volume ≤ M := by
    unfold v
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
    refine ((h₄' hf.1 hf.2).1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ hC.le)) hnorm)).trans (le_max_left _ _)
    norm_num [decay,ENNReal.toReal_inv]
    exact Real.rpow_le_rpow_of_nonpos hδ ht.1 (by norm_num)
  have he : EqOn v (T.forward a h u s f) W := fun y hy => indicator_of_mem (hw hy) _
  refine ⟨(memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (hv.trans_lt hM), hv,
    (hs.mono hw).congr he, ?_⟩
  intro i
  have hd : Dx i v =ᵐ[dx W] Dx i (T.forward a h u s f) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    have hy' : v =ᶠ[𝓝 y] T.forward a h u s f :=
      (ho.eventually_mem hy).mono (fun _ hp => he hp)
    rw [Dx,Dx,hy'.fderiv_eq]
  have hd' := h₂ a ha h hh s f (by simpa [Window.velocity,Datum] using hf) _ hτ
  simp only [Window.output,Window.flow,Bool.false_eq_true,↓reduceIte,ENNReal.ofReal_ofNat,
    add_sub_cancel] at hd'
  rw [eLpNorm_congr_ae hd]
  refine ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hw)).trans
    ((Window.dx_norm_le i _ _ _).trans hd')).trans ?_
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hδ ht.1 (by norm_num)) hL.le)) hnorm).trans (le_max_right _ _)

theorem lag_pair (A : Operators K T P) (hd : Compact.SequenceData K T E Q t)
    (R : Region K Q V W) (G : Tests V g B) (hδ : 0 < δ) (hD : D < ⊤)
    (hr : ∀ᶠ n in atTop, t n - r n ∈ Icc δ 1)
    (hv : ∀ᶠ n in atTop, Datum (exterior K (Q n).a) (v n) ∧
      eLpNorm (v n) 2 (dx (exterior K (Q n).a)) ≤ D) :
    Tendsto (fun n => pairing (exterior K (Q n).a)
      (T.forward (Q n).a (Q n).h (t n) (r n) (v n)) (g n)) atTop (𝓝 0) := by
  obtain ⟨M,hM,h⟩ := lag_bound (W := W) A hδ hD
  let y := fun n => (exterior K (Q n).a).indicator
    (T.forward (Q n).a (Q n).h (t n) (r n) (v n))
  refine (R.localCompact (v := y) G hM ?_).congr fun n => ?_
  · filter_upwards [hr,hv,R.away] with n hn hu hs
    exact h _ (hd.solution n).1 _ (Tested.speed (hd.solution n).2.2.1) _ _ hn _ hu.1 hu.2 hs R.openW
  exact Tested.dot_indicator_left (Tested.measurable_exterior A.body _) _ _

end Finn.Probe
