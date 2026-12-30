-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ProbeLag
public import Finn.Vanish

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

abbrev Delay := Ioc (0:ℝ) 1

def observe (K : Set Plane) (T : Evolution) (Q : Trajectory) (t s : ℝ) (f g : Field) : ℝ :=
  pairing (exterior K Q.a) (T.projected Q.a Q.h t s f) g

theorem lag_project (A : Operators K T P) (hd : Compact.SequenceData K T E Q t)
    (R : Region K Q V W) (G : Tests V g B) {δ : ℝ} (hδ : 0 < δ) (hD : D < ⊤)
    (hr : ∀ᶠ n in atTop, t n - r n ∈ Icc δ 1)
    (hv : ∀ n, MemLp (v n) 2 volume ∧ eLpNorm (v n) 2 volume ≤ D) :
    Tendsto (fun n => observe K T (Q n) (t n) (r n) (v n) (g n)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := A.helmholtz 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hc
  have hm (n : ℕ) := (hv n).1.restrict (exterior K (Q n).a)
  let f := fun n => P (Q n).a (v n)
  have hf (n : ℕ) : Datum (exterior K (Q n).a) (f n) ∧
      eLpNorm (f n) 2 (dx (exterior K (Q n).a)) ≤ ENNReal.ofReal C * D := by
    obtain ⟨hp,hs,hb⟩ := hc _ (hd.solution n).1 _ (hm n)
    exact ⟨⟨hp,hs⟩,hb.trans (mul_le_mul_right
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hv n).2) _)⟩
  refine (lag_pair A hd R G hδ (by finiteness) hr (Eventually.of_forall hf)).congr' ?_
  filter_upwards [hr] with n hn
  have hq := hd.solution n
  have he := (A.project _ hq.1 _ (Tested.speed hq.2.2.1) _ _
    (sub_pos.mp (hδ.trans_le hn.1))).2 _ (hm n)
  exact DualMild.pairing_congr he.symm EventuallyEq.rfl

/-- L² boundedness needs no lower cutoff on the lag. -/
theorem bounded (A : Operators K T P) (hd : Compact.SequenceData K T E Q t)
    (G : Tests V g B) (hD : D < ⊤) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ n, ∀ s, t n-s ∈ Delay → ∀ f, MemLp f 2 volume →
      eLpNorm f 2 volume ≤ D → ‖observe K T (Q n) (t n) s f (g n)‖ₑ ≤ M := by
  obtain ⟨C,_,hc⟩ := A.helmholtz 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hc
  obtain ⟨L,_,hl⟩ := A.window 1 one_pos 2 (by norm_num) 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hl
  have hB := G.finite
  refine ⟨ENNReal.ofReal L * (ENNReal.ofReal C * D) * B,by finiteness,?_⟩
  intro n s hs f hf hnorm
  have hq := hd.solution n
  have hh := Tested.speed hq.2.2.1
  have hf' := hf.restrict (exterior K (Q n).a)
  obtain ⟨hu,hsol,hb⟩ := hc _ hq.1 f hf'
  have hlt := sub_pos.mp hs.1
  have hw := (hl _ hq.1 _ hh _ _ hs).1 _ hu hsol |>.1
  norm_num [decay] at hw
  have hv := (Tested.velocity_mem A.window (by norm_num) (by finiteness) hq.1 hh hlt hu hsol).1
  have hg := (G.mem n 2).restrict (exterior K (Q n).a)
  rw [observe,DualMild.pairing_congr ((A.project _ hq.1 _ hh _ _ hlt).2 _ hf') EventuallyEq.rfl]
  have h := Window.pairing_le (Ω := exterior K (Q n).a)
    (f := T.forward (Q n).a (Q n).h (t n) s (P (Q n).a f)) (g := g n)
    (by constructor <;> norm_num : Real.HolderConjugate 2 2)
  rw [ENNReal.ofReal_ofNat] at h
  refine (h hv hg.eLpNorm_lt_top).trans (mul_le_mul' (hw.trans (mul_le_mul_right
    (hb.trans (mul_le_mul_right ?_ _)) _)) ?_)
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hnorm
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (G.bound n)

theorem max_zero (F : ℕ → ℝ → ℝ≥0∞)
    (h : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (τ : ℕ → ℝ), (∀ n, τ n ∈ Delay) →
      ∀ b ∈ Icc (0:ℝ) 1, Tendsto τ atTop (𝓝 b) →
      Tendsto (fun n => F (σ n) (τ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ d : Delay, F n d) atTop (𝓝 0) := by
  refine Vanish.tendsto_iSup_of_subseq (fun n (d : Delay) => F n d) ?_
  intro σ hσ τ
  obtain ⟨b,hb,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun n => (τ n : ℝ))
    (fun n => Ioc_subset_Icc_self (τ n).property)
  exact ⟨φ,hφ,h (σ ∘ φ) (hσ.comp hφ) (fun n => τ (φ n))
    (fun n => (τ (φ n)).property) b hb hlim⟩

end Finn.Probe
