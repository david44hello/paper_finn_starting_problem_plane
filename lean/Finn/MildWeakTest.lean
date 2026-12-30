-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! The adjoint expression is smooth in space. Its time coefficient only
needs to be continuous. All its spatial slices share a compact support. -/

variable {Ω : Set Plane} {I : Set ℝ} {φ ψ : Flow} {h : Speed}

def time (φ : Flow) : Flow := fun t y => deriv (fun r => φ r y) t
def space (i : Fin 2) (φ : Flow) : Flow := fun t => Dx i (φ t)
def adj (h : Speed) (φ : Flow) : Flow :=
  fun t y => time φ t y + h t • Dx 0 (φ t) y + lap (φ t) y

structure Probe (Ω : Set Plane) (I : Set ℝ) (φ : Flow) : Prop where
  cont : Continuous (Function.uncurry φ)
  compact : HasCompactSupport (Function.uncurry φ)
  supp : tsupport (Function.uncurry φ) ⊆ I ×ˢ Ω
  smooth : ∀ t, ContDiff ℝ ∞ (φ t)

structure Smooth (Ω : Set Plane) (I : Set ℝ) (φ : Flow) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry φ)
  compact : HasCompactSupport (Function.uncurry φ)
  supp : tsupport (Function.uncurry φ) ⊆ I ×ˢ Ω

theorem smooth_of_test (hφ : Test Ω I φ) : Smooth Ω I φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.1⟩

theorem Smooth.probe (hφ : Smooth Ω I φ) : Probe Ω I φ :=
  ⟨hφ.smooth.continuous, hφ.compact, hφ.supp, fun _ =>
    hφ.smooth.comp (contDiff_const.prodMk contDiff_id)⟩

private theorem Smooth.partialDeriv (hφ : Smooth Ω I φ) (v : ℝ × Plane)
    (he : ∀ p : ℝ × Plane, ψ p.1 p.2 = fderiv ℝ (Function.uncurry φ) p v) :
    Smooth Ω I ψ := by
  have hd : Function.uncurry ψ = fun p => fderiv ℝ (Function.uncurry φ) p v := funext he
  constructor <;> rw [hd]
  · exact (hφ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · exact hφ.compact.fderiv_apply ℝ v
  · exact (tsupport_fderiv_apply_subset ℝ v).trans hφ.supp

theorem time_dir (h : Smooth Ω I φ) (p : ℝ × Plane) :
    time φ p.1 p.2 = fderiv ℝ (Function.uncurry φ) p (1,0) := by
  have hd := (h.smooth.differentiable (by simp) p).hasFDerivAt
  exact (hd.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

theorem space_dir (h : Smooth Ω I φ) (i : Fin 2) (p : ℝ × Plane) :
    space i φ p.1 p.2 = fderiv ℝ (Function.uncurry φ) p (0,axis i) := by
  have hd := (h.smooth.differentiable (by simp) p).hasFDerivAt
  have he := hd.comp p.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) p.2))
  exact congrArg (fun L : Plane →L[ℝ] Vec => L (axis i)) he.fderiv

theorem Smooth.space (hφ : Smooth Ω I φ) (i : Fin 2) : Smooth Ω I (space i φ) :=
  hφ.partialDeriv (0, axis i) (space_dir hφ i)

theorem Smooth.time (hφ : Smooth Ω I φ) : Smooth Ω I (time φ) :=
  hφ.partialDeriv (1, 0) (time_dir hφ)

theorem lap_sum (f : Field) : lap f = Dx 0 (Dx 0 f) + Dx 1 (Dx 1 f) := by
  funext y
  simp [lap,Fin.sum_univ_two]

theorem Probe.add (hφ : Probe Ω I φ) (hψ : Probe Ω I ψ) : Probe Ω I (φ + ψ) :=
  ⟨hφ.cont.add hψ.cont, hφ.compact.add hψ.compact,
    (tsupport_add _ _).trans (union_subset hφ.supp hψ.supp),
    fun t => (hφ.smooth t).add (hψ.smooth t)⟩

theorem Probe.smul (hφ : Probe Ω I φ) (hh : Continuous h) :
    Probe Ω I (fun t => h t • φ t) :=
  ⟨(hh.comp continuous_fst).smul hφ.cont,
    hφ.compact.smul_left (f := h ∘ Prod.fst),
    (tsupport_smul_subset_right (h ∘ Prod.fst) _).trans hφ.supp,
    fun t => (hφ.smooth t).const_smul (h t)⟩

theorem Smooth.adj (hφ : Smooth Ω I φ) (hh : Continuous h) : Probe Ω I (adj h φ) := by
  have he : MildWeak.adj h φ = (MildWeak.time φ + (fun t => h t • MildWeak.space 0 φ t)) +
      (MildWeak.space 0 (MildWeak.space 0 φ) + MildWeak.space 1 (MildWeak.space 1 φ)) := by
    funext t y
    simp only [MildWeak.adj, Pi.add_apply, Pi.smul_apply, lap, Fin.sum_univ_two, MildWeak.space]
  rw [he]
  exact (hφ.time.probe.add ((hφ.space 0).probe.smul hh)).add
    (((hφ.space 0).space 0).probe.add ((hφ.space 1).space 1).probe)

theorem Probe.zero (hφ : Probe Ω I φ) {t : ℝ} (ht : t ∉ I) : φ t = 0 :=
  funext fun y => image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) (x := (t,y))
    (fun hy => ht (hφ.supp hy).1)

theorem Probe.slice (hφ : Probe Ω I φ) (t : ℝ) : SmoothTest Ω (φ t) := by
  have hs : tsupport (φ t) ⊆ (fun y => (t,y)) ⁻¹' tsupport (Function.uncurry φ) := by
    refine closure_minimal (fun y hy => subset_tsupport (Function.uncurry φ)
      (show (t,y) ∈ Function.support (Function.uncurry φ) from hy)) ?_
    exact (isClosed_tsupport _).preimage (continuous_const.prodMk continuous_id)
  refine ⟨hφ.smooth t, ?_, fun y hy => (hφ.supp (hs hy)).2⟩
  exact (hφ.compact.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
    (fun y hy => ⟨(t,y), hs hy, rfl⟩)

theorem Probe.mem (hφ : Probe Ω I φ) (p : ℝ≥0∞) (t : ℝ) : MemLp (φ t) p (dx Ω) :=
  ((hφ.smooth t).continuous.memLp_of_hasCompactSupport (μ := volume)
    (hφ.slice t).2.1).restrict _

theorem Probe.uniform (hφ : Probe Ω I φ) (p : ℝ≥0∞) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t, eLpNorm (φ t) p (dx Ω) ≤ C := by
  let S := Prod.snd '' tsupport (Function.uncurry φ)
  have hs : IsCompact S := hφ.compact.image continuous_snd
  obtain ⟨B,hB⟩ := hφ.compact.exists_bound_of_continuousOn hφ.cont.continuousOn
  have hi := memLp_indicator_const (μ := volume) p hs.measurableSet.nullMeasurableSet
    B (.inr hs.measure_lt_top.ne)
  refine ⟨_, hi.eLpNorm_lt_top, fun t => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (eLpNorm_mono ((hφ.smooth t).continuous.aestronglyMeasurable) ?_)⟩
  intro y
  by_cases hy : (t,y) ∈ tsupport (Function.uncurry φ)
  · rw [indicator_of_mem (show y ∈ S from ⟨(t,y),hy,rfl⟩)]
    exact (hB (t,y) hy).trans (le_abs_self B |>.trans_eq (Real.norm_eq_abs _).symm)
  · have hz : φ t y = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) hy
    rw [hz, norm_zero]
    exact norm_nonneg _

/-- The compact time projection fits strictly between two admissible times,
including when the test is identically zero. -/
theorem window {P : Trajectory} (hp : P.Admissible) (hφ : Test Ω P.I φ) :
    ∃ s b : ℝ, s ∈ P.I ∧ b ∈ P.I ∧ s < b ∧ Test Ω (Ioo s b) φ := by
  let S := Prod.fst '' tsupport (Function.uncurry φ)
  have hc : IsCompact S := hφ.2.1.image continuous_fst
  have hi : S ⊆ P.I := by
    rintro _ ⟨p,hp',rfl⟩
    exact (hφ.2.2.1 hp').1
  have hb : ∃ b ∈ P.I, ∀ t ∈ S, t < b := by
    rcases hp.1 with h | ⟨u,h⟩
    · obtain ⟨a,ha⟩ := hc.bddAbove
      exact ⟨a+1, by rw [h]; exact mem_univ _, fun t ht => (ha ht).trans_lt (lt_add_one a)⟩
    · rw [h] at hi ⊢
      rcases S.eq_empty_or_nonempty with he | hn
      · exact ⟨u-1, sub_lt_self u one_pos, fun t ht => (he ▸ ht : t ∈ (∅ : Set ℝ)).elim⟩
      · obtain ⟨a,ha,hm⟩ := hc.exists_isMaxOn hn continuousOn_id
        obtain ⟨b,hab,hbu⟩ := exists_between (show a < u from hi ha)
        exact ⟨b, hbu, fun t ht => (hm ht).trans_lt hab⟩
  obtain ⟨b,hb,hlt⟩ := hb
  obtain ⟨a,ha⟩ := hc.bddBelow
  have hs : min a b - 1 < b := (sub_lt_self _ one_pos).trans_le (min_le_right _ _)
  refine ⟨_, b, Tested.earlier hp hb hs, hb, hs, hφ.1, hφ.2.1, ?_, hφ.2.2.2⟩
  intro p h
  have hm : p.1 ∈ S := ⟨p,h,rfl⟩
  exact ⟨⟨(sub_lt_self _ one_pos).trans_le ((min_le_left _ _).trans (ha hm)), hlt _ hm⟩,
    (hφ.2.2.1 h).2⟩

end Finn.MildWeak
