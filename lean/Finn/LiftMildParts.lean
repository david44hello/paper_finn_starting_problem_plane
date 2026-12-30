-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestEnergy
public import Finn.RestartNormLinear
public import Finn.MildWeakParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

open MildWeak EnergyTest

/-! The zero-boundary unknown is v + wall. Its regular body force is
bulk and its singular body force is l E dh. The two integration by parts
steps below use only smooth compact tests and the continuous BV speed. -/

variable {K Ω : Set Plane} {E : Field} {h : Speed} {l k : ℝ} {φ : Flow}

def wall (h : Speed) (l : ℝ) (E : Field) : Flow := fun t => (l * h t) • E

def bulk (h : Speed) (l : ℝ) (E : Field) : Flow :=
  fun t => (l * h t ^ 2) • Dx 0 E - (l * h t) • lap E

def Work (Ω : Set Plane) (f : ℝ × Plane → ℝ) (c : ℝ) : Prop :=
  Integrable f (volume.prod (dx Ω)) ∧ (∫ p, f p ∂volume.prod (dx Ω)) = c

theorem Work.sub {f g : ℝ × Plane → ℝ} {c d : ℝ} (hf : Work Ω f c) (hg : Work Ω g d) :
    Work Ω (f - g) (c - d) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub' hf.1 hg.1, hf.2, hg.2]⟩

theorem Work.add {f g : ℝ × Plane → ℝ} {c d : ℝ} (hf : Work Ω f c) (hg : Work Ω g d) :
    Work Ω (f + g) (c + d) :=
  ⟨hf.1.add hg.1, by rw [integral_add' hf.1 hg.1, hf.2, hg.2]⟩

theorem wall_weak (hh : Start h) (hE : Lift E) : WeakContinuous Ω (wall h l E) := by
  refine ⟨fun _ _ => ((Tested.lift_memLp hE).restrict _).const_smul _, fun g _ => ?_⟩
  simp only [wall, Pi.smul_apply, real_inner_smul_left, integral_const_mul]
  exact ((continuous_const.mul hh.1).mul continuous_const).continuousOn

theorem wall_cont (hh : Start h) (hE : Lift E) :
    Continuous (Function.uncurry (wall h l E)) :=
  (continuous_const.mul (hh.1.comp continuous_fst)).smul (hE.1.continuous.comp continuous_snd)

theorem bulk_cont (hh : Start h) (hE : Lift E) :
    Continuous (Function.uncurry (bulk h l E)) :=
  ((continuous_const.mul ((hh.1.comp continuous_fst).pow 2)).smul
    ((Vorticity.smooth_Dx hE.1 0).continuous.comp continuous_snd)).sub
    ((continuous_const.mul (hh.1.comp continuous_fst)).smul
      ((Dirichlet.continuous_lap hE.1).comp continuous_snd))

theorem bulk_mem (hh : Start h) (hE : Lift E) :
    MemLp (Function.uncurry (bulk h l E)) 2 (cylinder Ω k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have mul {g : Field} (hg : MemLp g 2 volume) {d : Speed} (hd : Continuous d) :
      MemLp (fun p : ℝ × Plane => (l * d p.1) • g p.2) 2 (cylinder Ω k) := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuous_const (y := l)).mul hd).continuousOn (s := Icc 0 k))
    have hm := (hg.restrict Ω).comp_snd (volume.restrict (Ioo (0:ℝ) k))
    refine (hm.const_smul B).of_le
      ((continuous_const.mul (hd.comp continuous_fst)).aestronglyMeasurable.smul
        hm.aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with p hp
    simp only [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((hB _ (Ioo_subset_Icc_self hp)).trans (le_abs_self B)) (norm_nonneg _)
  exact (mul (Tested.dx_memLp hE) (hh.1.pow 2)).sub (mul (Tested.lap_memLp hE) hh.1)

theorem window_pos (hφ : Test Ω (Ioi 0) φ) : ∃ k > 0, Test Ω (Ioo 0 k) φ := by
  obtain ⟨b,hb⟩ := (hφ.2.1.image continuous_fst).bddAbove
  refine ⟨max b 0 + 1, (le_max_right b 0).trans_lt (lt_add_one _),
    hφ.1, hφ.2.1, ?_, hφ.2.2.2⟩
  intro p hp
  exact ⟨⟨(hφ.2.2.1 hp).1, ((hb ⟨p,hp,rfl⟩).trans (le_max_left _ _)).trans_lt
    (lt_add_one _)⟩, (hφ.2.2.1 hp).2⟩

private theorem pair_compact {u : Flow} {I : Set ℝ} (hu : Continuous (Function.uncurry u))
    (hg : Probe Ω I φ) :
    Integrable (fun p : ℝ × Plane => inner ℝ (u p.1 p.2) (φ p.1 p.2))
      (volume.prod (dx Ω)) := by
  have : IsLocallyFiniteMeasure (dx Ω) := by unfold dx; infer_instance
  exact (hu.inner hg.cont).integrable_of_hasCompactSupport
    (hg.compact.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun p hp he =>
      hp (by change φ p.1 p.2 = 0 at he; simp [he])))

private theorem move_lap {g : Field} (hE : Lift E) (hg : SmoothTest univ g) :
    Weak.dot E (lap g) = Weak.dot (lap E) g := by
  have hd (i : Fin 2) := Vorticity.smooth_Dx hE.1 i
  have ht (i : Fin 2) := Tested.smooth_Dx hg i
  simp only [Weak.dot, lap_sum, Pi.add_apply, inner_add_right, inner_add_left]
  rw [integral_add (Dirichlet.int_dot hE.1.continuous (Tested.smooth_Dx (ht 0) 0))
      (Dirichlet.int_dot hE.1.continuous (Tested.smooth_Dx (ht 1) 1)),
    integral_add (Dirichlet.int_dot (Vorticity.smooth_Dx (hd 0) 0).continuous hg)
      (Dirichlet.int_dot (Vorticity.smooth_Dx (hd 1) 1).continuous hg),
    Dirichlet.parts_dot (hd 0) hg, Dirichlet.parts_dot (hd 1) hg,
    Dirichlet.parts_dot hE.1 (ht 0), Dirichlet.parts_dot hE.1 (ht 1), neg_neg, neg_neg]

private theorem wall_slice (hΩ : MeasurableSet Ω) (hh : Start h) (hE : Lift E)
    {I : Set ℝ} (hφ : Smooth Ω I φ) (t : ℝ) :
    pairing Ω (wall h l E t) (adj h φ t) + pairing Ω (bulk h l E t) (φ t) =
      h t * Weak.dot (l • E) (time φ t) := by
  have hg : SmoothTest univ (φ t) :=
    ⟨(hφ.probe.slice t).1,(hφ.probe.slice t).2.1,subset_univ _⟩
  have ht : SmoothTest univ (time φ t) :=
    ⟨(hφ.time.probe.slice t).1,(hφ.time.probe.slice t).2.1,subset_univ _⟩
  have hd := Tested.smooth_Dx hg 0
  have hl : SmoothTest univ (lap (φ t)) := by
    rw [lap_sum]
    have h0 := Tested.smooth_Dx hd 0
    have h1 := Tested.smooth_Dx (Tested.smooth_Dx hg 1) 1
    exact ⟨h0.1.add h1.1,h0.2.1.add h1.2.1,subset_univ _⟩
  have hi := Dirichlet.int_dot hE.1.continuous ht
  have hj := (Dirichlet.int_dot hE.1.continuous hd).const_mul (h t)
  have he : Weak.dot E (adj h φ t) = Weak.dot E (time φ t) -
      h t * Weak.dot (Dx 0 E) (φ t) + Weak.dot (lap E) (φ t) := by
    rw [← move_lap hE hg]
    simp only [Weak.dot, adj, inner_add_right, real_inner_smul_right]
    erw [integral_add (hi.add hj) (Dirichlet.int_dot hE.1.continuous hl),
      integral_add hi hj, integral_const_mul, Dirichlet.parts_dot hE.1 hg 0]
    ring
  rw [Tested.pairing_eq_dot hΩ ((hφ.adj hh.1).slice t).2.2,
    Tested.pairing_eq_dot hΩ (hφ.probe.slice t).2.2, wall, Tested.dot_smul_left,
    he, bulk, Tested.dot_sub_left
      (u := (l * h t ^ 2) • Dx 0 E) (v := (l * h t) • lap E)
      (Dirichlet.int_dot (continuous_const.smul (Vorticity.smooth_Dx hE.1 0).continuous) hg)
      (Dirichlet.int_dot (continuous_const.smul (Dirichlet.continuous_lap hE.1)) hg),
    Tested.dot_smul_left, Tested.dot_smul_left, Tested.dot_smul_left]
  ring

/-- The tested lift identity, including the acceleration measure. No
absolute continuity of h and no evolution equation for v is required. -/
theorem wall_work (hK : Body K) (a : ℝ) (hE : Lift E) (hh : Start h)
    (hφ : Test (exterior K a) (Ioi 0) φ) :
    Work (exterior K a) (density h (wall h l E) (bulk h l E) 0 φ)
      (-(∫ r, pairing (exterior K a) (l • E) (φ r) ∂(drive h hh).measure)) := by
  obtain ⟨b,hb,hbφ⟩ := window_pos hφ
  let P := whole a (drive h hh) 0 0 l
  have hP : P.Admissible := by
    refine ⟨.inl rfl,.inr ⟨0,?_,fun _ _ => ⟨rfl,rfl⟩⟩⟩
    simp only [P, whole, add_zero]
    exact hh
  have hs := smooth_of_test hbφ
  have hI := pair_compact (wall_cont (l := l) hh hE) (hs.adj hh.1)
  have hJ := pair_compact (bulk_cont (l := l) hh hE) hs.probe
  have : SFinite (dx (exterior K a)) := by unfold dx; infer_instance
  have hD : density h (wall h l E) (bulk h l E) 0 φ =
      (fun p : ℝ × Plane => inner ℝ (wall h l E p.1 p.2) (adj h φ p.1 p.2)) +
      (fun p : ℝ × Plane => inner ℝ (bulk h l E p.1 p.2) (φ p.1 p.2)) := by
    funext p
    simp [density, pair, adj, time]
  rw [hD]
  refine ⟨hI.add hJ, ?_⟩
  rw [integral_prod _ (hI.add hJ)]
  change (∫ t, ∫ y, inner ℝ (wall h l E t y) (adj h φ t y) +
      inner ℝ (bulk h l E t y) (φ t y) ∂dx (exterior K a)) = _
  have he (t : ℝ) : (∫ y, inner ℝ (wall h l E t y) (adj h φ t y) +
      inner ℝ (bulk h l E t y) (φ t y) ∂dx (exterior K a)) = liftRate P E φ t := by
    erw [integral_add
      (Tested.integrable_inner (((Tested.lift_memLp (p := 2) hE).restrict _).const_smul
        (l * h t)) ((hs.adj hh.1).mem 2 t))
      (Tested.integrable_inner ((Tested.source_memLp (p := 2) hE P t).restrict _)
        (hs.probe.mem 2 t))]
    exact wall_slice (Tested.measurable_exterior hK a) hh hE hs t
  simp_rw [he]
  have h₁ : (∫ t in Ioo 0 b, liftRate P E φ t) = ∫ t, liftRate P E φ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      simp [liftRate, hs.time.probe.zero ht, Weak.dot]
  have h₂ : (∫ t in Ioo 0 b, pairing (exterior K a) (l • E) (φ t) ∂P.h.measure) =
      ∫ t, pairing (exterior K a) (l • E) (φ t) ∂P.h.measure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      simp [hs.probe.zero ht, pairing]
  rw [← h₁]
  exact (lift_cancel hK hE hP hb hs).2.trans (congrArg Neg.neg h₂)

end Finn.LiftMild
