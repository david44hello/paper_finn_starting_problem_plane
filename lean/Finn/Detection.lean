-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.History
public import Finn.Difference
public import Finn.TestedSpace
public import Finn.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Weak

open _root_.Finn.Compact

/-- The classical whole-plane Helmholtz decomposition and density of smooth
solenoidal fields, before the extra cutoff at the origin. -/
def PlaneDensity : Prop :=
  ∀ f : Field, MemLp f (4/3) volume →
    ∃ p : Field, MemLp p (4/3) volume ∧
      (∀ u : Field, MemLp u 4 volume → Solenoidal univ u → dot u f = dot u p) ∧
      ∀ δ : ℝ, 0 < δ → ∃ g, SmoothTest univ g ∧ (∀ y, divV g y = 0) ∧
        eLpNorm (p-g) (4/3) volume ≤ ENNReal.ofReal δ

def PointRemoval : Prop :=
  ∀ g, SmoothTest univ g → (∀ y, divV g y = 0) →
    ∀ δ : ℝ, 0 < δ → ∃ φ, test φ ∧ eLpNorm (g-φ) (4/3) volume ≤ ENNReal.ofReal δ

private theorem projected (hp : PlaneDensity) (hr : PointRemoval)
    {f : Field} (hf : MemLp f (4/3) volume) (δ : ℝ) (hd : 0 < δ) :
    ∃ g, test g ∧ ∀ (u : Field) (M : ℝ), 0 ≤ M → Solenoidal univ u →
      eLpNorm u 4 volume ≤ ENNReal.ofReal M → |dot u f - dot u g| ≤ M * δ := by
  obtain ⟨p,hp',hproj,hden⟩ := hp f hf
  obtain ⟨v,hv,hv₀,hv'⟩ := hden (δ/2) (half_pos hd)
  obtain ⟨g,hg,hg'⟩ := hr v hv hv₀ (δ/2) (half_pos hd)
  have hvnorm : eLpNorm (p-g) (4/3) volume ≤ ENNReal.ofReal δ := by
    have heq : p-g = p-v+(v-g) := by abel
    rw [heq]
    have ht : (1:ℝ≥0∞) ≤ 4/3 := by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
      norm_num
    refine (eLpNorm_add_le ht).trans ((add_le_add hv' hg').trans_eq ?_)
    rw [← ENNReal.ofReal_add (half_pos hd).le (half_pos hd).le, add_halves]
  refine ⟨g,hg,?_⟩
  intro u M hM hsol hsize
  have hu : MemLp u 4 volume :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (hsize.trans_lt ENNReal.ofReal_lt_top)
  have hgm : MemLp g (4/3) volume := hg.1.1.continuous.memLp_of_hasCompactSupport hg.1.2.1
  have := Tested.conjugate
  rw [hproj u hu hsol, ← Tested.dot_sub_right (Tested.integrable_inner hu hp')
    (Tested.integrable_inner hu hgm)]
  exact DotHolder.dot_le hM hd.le hsize hvnorm

variable {K : Set Plane} {T : Evolution} {E : Field}

private theorem solenoidal_filled {P : Trajectory} {t : ℝ}
    (hK : Body K) (hE : Lift E) (hs : P.Solution K T E) (ht : t ∈ P.I) :
    Solenoidal univ (filled K E P t) := by
  let Ω := exterior K P.a
  let c := P.lam * P.h t
  have hm : MeasurableSet Ω :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => P.a • y) by fun_prop)).measurableSet.compl
  have hE₄ : MemLp E 4 volume := hE.1.continuous.memLp_of_hasCompactSupport hE.2.1
  have hV : MemLp (P.v t) 4 (dx Ω) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((le_biSup (fun s => eLpNorm (P.v s) 4 (dx Ω)) ht).trans_lt hs.2.2.2.2.2.2.1)
  have hZ : MemLp (Ω.indicator (P.z E t)) 4 volume := by
    rw [memLp_indicator_iff_restrict hm.nullMeasurableSet]
    exact hV.add ((hE₄.const_smul c).restrict Ω)
  have hEs := (Geometry.datum_of_smoothTest (Ω := univ)
    (u := E) ⟨hE.1,hE.2.1,subset_univ _⟩ hE.2.2.2.1).2
  refine Difference.solenoidal_sub (by simpa [dx] using hZ)
    (by simpa [dx] using hE₄.const_smul c) ?_ ?_
  · intro φ hφ
    have heq : (fun y => ∑ i, (Ω.indicator (P.z E t) y) i * Dx i φ y) =
        Ω.indicator (fun y => ∑ i, P.z E t y i * Dx i φ y) := by
      funext y
      by_cases hy : y ∈ Ω <;> simp [hy]
    change (∫ y, ∑ i, Ω.indicator (P.z E t) y i * Dx i φ y ∂dx univ) = 0
    rw [heq, dx, Measure.restrict_univ, integral_indicator hm]
    exact hs.2.2.2.2.2.1 t ht φ hφ
  · intro φ hφ
    change (∫ y, ∑ i, (c • E) y i * Dx i φ y ∂dx univ) = 0
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, integral_const_mul, hEs φ hφ, mul_zero]

private theorem filled_eq {P : Trajectory} {s : ℝ} {y : Plane}
    (h : y ∈ exterior K P.a) : filled K E P s y = P.v s y := by
  simp [filled, h, Trajectory.z]

private theorem difference_tendsto {P : ℕ → Trajectory} {t : ℕ → ℝ}
    (hK : Body K) (hE : Lift E) (hd : SequenceData K T E P t)
    {f : Field} (hf : MemLp f (4/3) volume) :
    Tendsto (fun n => dot (slice K P t n - filled K E (P n) (t n)) f) atTop (𝓝 0) := by
  let A := fun n => (exterior K (P n).a)ᶜ
  let c : ℕ → ℝ := fun n => (P n).lam * (P n).h (t n)
  have hm (n : ℕ) : MeasurableSet (A n) :=
    ((hK.2.2.1.image (show Continuous (fun y : Plane => (P n).a • y) by fun_prop)).measurableSet.compl).compl
  have heq (n : ℕ) : slice K P t n - filled K E (P n) (t n) = (A n).indicator (c n • E) := by
    funext y
    by_cases hy : y ∈ exterior K (P n).a
    · simp [slice, filled_eq (E := E) (P := P n) hy, A, hy]
    · simp [slice, filled, hy, A, c]
  have hE₄ : MemLp E 4 volume := hE.1.continuous.memLp_of_hasCompactSupport hE.2.1
  have := Tested.conjugate
  have hi := Tested.integrable_inner hE₄ hf
  simp_rw [heq, dot]
  rw [← integral_zero Plane ℝ (μ := volume)]
  apply tendsto_integral_of_dominated_convergence (fun y => ‖inner ℝ (E y) (f y)‖)
  · exact fun n => ((hE₄.const_smul (c n)).indicator (hm n).nullMeasurableSet).aestronglyMeasurable.inner
      hf.aestronglyMeasurable
  · exact hi.norm
  · intro n
    have hlam := (hd.solution n).2.1
    have hh := drive_bounds (hd.solution n).2.2.1 (t n)
    have hc : |c n| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hlam.1 hh.1)]
      exact (mul_le_of_le_one_right hlam.1 hh.2).trans hlam.2
    filter_upwards with y
    by_cases hy : y ∈ A n
    · rw [indicator_of_mem hy, Pi.smul_apply, real_inner_smul_left, norm_mul, Real.norm_eq_abs (c n)]
      exact mul_le_of_le_one_left (norm_nonneg _) hc
    · simp [hy]
  · filter_upwards [volume.ae_ne (0:Plane)] with y hy
    have hsep : ∀ᶠ n in atTop, y ∈ exterior K (P n).a := by
      have hgood : ∀ᶠ a in 𝓝 (0:ℝ), y ∈ exterior K a := by
        let S := {q : ℝ × Plane | q.1 • q.2 ≠ y}
        have ho : IsOpen S := isOpen_ne_fun (continuous_fst.smul continuous_snd) continuous_const
        have hsub : {(0:ℝ)} ×ˢ K ⊆ S := by
          rintro ⟨a,z⟩ ⟨ha,_⟩
          change a • z ≠ y
          simpa [show a = 0 from ha] using hy.symm
        obtain ⟨u,v,hu,_,h0,hv,huv⟩ := generalized_tube_lemma isCompact_singleton hK.2.2.1 ho hsub
        filter_upwards [hu.mem_nhds (h0 rfl)] with a ha
        rintro ⟨z,hz,he⟩
        exact (huv (show (a,z) ∈ u ×ˢ v from ⟨ha,hv hz⟩)) he
      exact (tendsto_nhds_of_tendsto_nhdsWithin hd.shrink).eventually hgood
    apply tendsto_const_nhds.congr'
    filter_upwards [hsep] with n hn
    simp [A,hn]


theorem detection (hK : Body K) (hE : Lift E) (hh : History K T E)
    (hp : PlaneDensity) (hr : PointRemoval) : Detection K T E := by
  intro P t hd htest
  have hmem := hd.slice_memLp hK.2.2.1
  refine ⟨hmem,?_⟩
  intro f _ hf
  let u := fun n => filled K E (P n) (t n)
  obtain ⟨M,hM,hbound⟩ := hh P t hd
  have hu (n : ℕ) : MemLp (u n) 4 volume :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((hbound n _ (hd.times n)).2.trans_lt ENNReal.ofReal_lt_top)
  have hsol (n : ℕ) : Solenoidal univ (u n) :=
    solenoidal_filled hK hE (hd.solution n) (hd.times n)
  have := Tested.conjugate
  have hdif (v : Field) (hv : MemLp v (4/3) volume) :
      Tendsto (fun n => dot (slice K P t n) v - dot (u n) v) atTop (𝓝 0) := by
    refine (difference_tendsto hK hE hd hv).congr' (Eventually.of_forall fun n => ?_)
    exact Tested.dot_sub_left (Tested.integrable_inner (hmem n) hv)
      (Tested.integrable_inner (hu n) hv)
  have ht (g : Field) (hg : test g) : Tendsto (fun n => dot (u n) g) atTop (𝓝 0) := by
    have hgm : MemLp g (4/3) volume := hg.1.1.continuous.memLp_of_hasCompactSupport hg.1.2.1
    simpa only [sub_zero, sub_sub_cancel] using (htest g hg).sub (hdif g hgm)
  have hlim : Tendsto (fun n => dot (u n) f) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let δ := ε / 2 / (M + 1)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨g,hg,hg'⟩ := projected hp hr hf δ hδ
    have hMδ : M * δ ≤ ε / 2 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    filter_upwards [Metric.tendsto_nhds.mp (ht g hg) _ (half_pos hε)] with n hn
    exact (dist_triangle _ (dot (u n) g) _).trans_lt ((add_lt_add_of_le_of_lt
      ((show dist (dot (u n) f) (dot (u n) g) ≤ M * δ from
        (Real.dist_eq _ _).le.trans (hg' _ M hM (hsol n) (hbound n _ (hd.times n)).2)).trans hMδ)
      hn).trans_eq (add_halves ε))
  simpa only [sub_add_cancel, add_zero, dot] using (hdif f hf).add hlim

end Finn.Weak
