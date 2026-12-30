-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution
public import Finn.Linear
public import Finn.Scale

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.LinearApply

/-! Proposition 7 for the trajectories of the linear problem. We first work with
extended norms, including in the scaling laws and the time supremum in Lemma 6. -/

variable {K : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}

theorem matrixSize_smul (A : Tensor) {c : ℝ} (hc : 0 ≤ c) :
    matrixSize (c • A) = c * matrixSize A := by
  unfold matrixSize
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem sizeX_smul (Ω : Set Plane) (u : Field) {c : ℝ} (hc : 0 ≤ c) :
    sizeX Ω (c • u) = ENNReal.ofReal c * sizeX Ω u := by
  unfold sizeX
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
  rw [xSlice_const_mul, abs_of_nonneg hc]

theorem sizeZ_smul (Ω : Set Plane) (F : Force) {c : ℝ} (hc : 0 ≤ c) :
    sizeZ Ω (c • F) = ENNReal.ofReal c * sizeZ Ω F := by
  unfold sizeZ
  simp only [Pi.smul_apply, matrixSize_smul _ hc]
  rw [← Real.eNorm_eq_ofReal hc]
  exact zSlice_smul Ω c (fun y => matrixSize (F y))

theorem scale_X (P : Trajectory) (K : Set Plane) {c : ℝ} (hc : 0 ≤ c) :
    (P.scale c).X K = ENNReal.ofReal c * P.X K := by
  simp only [Trajectory.X, Trajectory.scale, Pi.smul_apply, sizeX_smul _ _ hc, ENNReal.mul_iSup]

theorem scale_α (P : Trajectory) (K : Set Plane) {c : ℝ} (hc : 0 ≤ c) :
    (P.scale c).α K = ENNReal.ofReal c * P.α K := by
  simp only [Trajectory.α, Trajectory.localSix, Trajectory.scale, Pi.smul_apply,
    eLpNorm_const_smul, Real.eNorm_eq_ofReal hc, ENNReal.mul_iSup]

theorem scale_Z (P : Trajectory) (K : Set Plane) {c : ℝ} (hc : 0 ≤ c) :
    (P.scale c).Z K = ENNReal.ofReal c * P.Z K := by
  simp only [Trajectory.Z, Trajectory.scale, Pi.smul_apply, sizeZ_smul _ _ hc, ENNReal.mul_iSup]

theorem annulus_subset_near (hK : Body K) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1/4)) :
    {y | radius y ∈ Ioo 1 (3/2)} ⊆ near (exterior K a) := by
  intro y hy
  refine ⟨?_, hy.2.trans (by norm_num)⟩
  rintro ⟨x, hx, rfl⟩
  have hr : radius (a • x) = a * radius x := by
    change Real.sqrt ((a * x.1) ^ 2 + (a * x.2) ^ 2) = a * radius x
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.1.le]
    rfl
  have hlt : radius x < 1 := hK.2.1 hx
  have hle := mul_le_of_le_one_right ha.1.le hlt.le
  exact hy.1.not_ge (hr.le.trans (hle.trans (ha.2.trans (by norm_num))))

theorem annulus_le_α (hK : Body K) (hP : P.Solution K T E) (t : ℝ) :
    P.annulus t ≤ P.α K := by
  refine iSup₂_le fun s hs => ?_
  have hm := Measure.restrict_mono_set volume (annulus_subset_near hK hP.1)
  exact (eLpNorm_mono_measure (P.v s) hm).trans (le_biSup (P.localSix K) hs.1)

/-- Lemma 5 controls the full norm by the near norm and the data. -/
theorem far_bound (hK : Body K) (hfar : FarEstimate K T E) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Trajectory, P.Solution K T E → P.α K < ⊤ →
      P.X K ≤ ENNReal.ofReal C * (P.α K + P.Z K) := by
  obtain ⟨C, hC, houter⟩ := hfar
  refine ⟨1 + C, by positivity, ?_⟩
  intro P hP hα
  rw [ENNReal.ofReal_add zero_le_one hC.le, ENNReal.ofReal_one, add_mul, one_mul]
  refine iSup₂_le fun t ht => ?_
  have htα : P.localSix K t ≤ P.α K := le_biSup (P.localSix K) ht
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (htα.trans_lt hα).ne
  unfold dx at hm
  unfold sizeX xSlice
  rw [eLpNorm_norm _ hm]
  exact add_le_add (htα.trans le_self_add) ((houter P hP t ht).trans
    (mul_le_mul_right (add_le_add_left (annulus_le_α hK hP t) _) _))

private theorem time_nonempty (hP : P.Solution K T E) : P.I.Nonempty := by
  rcases hP.2.2.1.1 with h | ⟨b, h⟩
  · rw [h]
    exact univ_nonempty
  · rw [h]
    exact ⟨b - 1, sub_lt_self _ zero_lt_one⟩

/-- If the supremum exceeds a threshold, choose a time at which the local norm
exceeds it. Lemma 6 rules this out for all sufficiently large indices. -/
theorem tendsto_α (hcompact : CompactEstimate K T E) (P : ℕ → Trajectory)
    (hP : ∀ n, (P n).Solution K T E) (ha : Tendsto (fun n => (P n).a) atTop (𝓝[>] 0))
    (hX : ∃ M : ℝ, ∀ n, (P n).X K ≤ ENNReal.ofReal M)
    (hZ : Tendsto (fun n => (P n).Z K) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).α K) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have pick (n : ℕ) : ∃ t ∈ (P n).I, ε < (P n).α K → ε < (P n).localSix K t := by
    by_cases h : ε < (P n).α K
    · obtain ⟨t, ht, htε⟩ := lt_biSup_iff.mp h
      exact ⟨t, ht, fun _ => htε⟩
    · obtain ⟨t, ht⟩ := time_nonempty (hP n)
      exact ⟨t, ht, fun h' => (h h').elim⟩
  choose t ht htime using pick
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hcompact P hP ha hX hZ t ht) ε hε] with n hn
  exact le_of_not_gt fun h => (htime n h).not_ge hn

private theorem Z_lt_top (hP : P.Solution K T E) : P.Z K < ⊤ :=
  hP.2.2.2.2.2.2.2.1

/-- The real tuples used in the scalar argument all come from solutions. -/
private def Realized (K : Set Plane) (T : Evolution) (E : Field) (a X α Z lam : ℝ) : Prop :=
  ∃ P : Trajectory, P.Solution K T E ∧ P.a = a ∧ (P.X K).toReal = X ∧
    (P.α K).toReal = α ∧ (P.Z K).toReal = Z ∧ P.lam = lam

private theorem realized_scale (hscale : Scaling K T E) :
    ∀ ⦃a X α Z lam⦄, Realized K T E a X α Z lam → ∀ c : ℝ, 0 < c → c * lam ≤ 1 →
      Realized K T E a (c * X) (c * α) (c * Z) (c * lam) := by
  rintro _ _ _ _ _ ⟨P, hP, rfl, rfl, rfl, rfl, rfl⟩ c hc hlam
  refine ⟨P.scale c, hscale P hP c hc hlam, rfl, ?_, ?_, ?_, rfl⟩
  all_goals simp only [scale_X _ _ hc.le, scale_α _ _ hc.le, scale_Z _ _ hc.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]

private theorem realized_compact (hcompact : CompactEstimate K T E)
    (hαfin : ∀ P : Trajectory, P.Solution K T E → P.α K < ⊤)
    (hXfin : ∀ P : Trajectory, P.Solution K T E → P.X K < ⊤)
    (a X α Z lam : ℕ → ℝ) (hR : ∀ n, Realized K T E (a n) (X n) (α n) (Z n) (lam n))
    (ha : Tendsto a atTop (𝓝[>] 0)) (hX : BddAbove (range X)) (hZ : Tendsto Z atTop (𝓝 0)) :
    Tendsto α atTop (𝓝 0) := by
  unfold Realized at hR
  choose P hP haP hXP hαP hZP _ using hR
  have ha' : Tendsto (fun n => (P n).a) atTop (𝓝[>] 0) := by simpa only [haP]
  have hX' : ∃ M : ℝ, ∀ n, (P n).X K ≤ ENNReal.ofReal M := by
    obtain ⟨M, hM⟩ := hX
    refine ⟨M, fun n => ?_⟩
    have hle : ((P n).X K).toReal ≤ M := (hXP n).le.trans (hM (mem_range_self n))
    exact (ENNReal.le_ofReal_iff_toReal_le (hXfin _ (hP n)).ne
      (ENNReal.toReal_nonneg.trans hle)).mpr hle
  have hZ' : Tendsto (fun n => (P n).Z K) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun n => (Z_lt_top (hP n)).ne)).mp
    simpa only [hZP]
  have h := (ENNReal.tendsto_toReal_zero_iff (fun n => (hαfin _ (hP n)).ne)).mpr
    (tendsto_α hcompact P hP ha' hX' hZ')
  simpa only [hαP] using h

/-- Proposition 7. The window argument supplies finiteness of the local L⁶
supremum. The lift enters through the solution estimates and scaling closure. -/
theorem proposition7 (hK : Body K) (_hE : Lift E) (hfar : FarEstimate K T E)
    (hcompact : CompactEstimate K T E)
    (hαfin : ∀ P : Trajectory, P.Solution K T E → P.α K < ⊤)
    (hscale : Scaling K T E) : LinearEstimate K T E := by
  obtain ⟨D, hD, hbound⟩ := far_bound hK hfar
  have hfin (P : Trajectory) (hP : P.Solution K T E) :
      ENNReal.ofReal D * (P.α K + P.Z K) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hαfin P hP, Z_lt_top hP⟩)
  have hXfin (P : Trajectory) (hP : P.Solution K T E) : P.X K < ⊤ :=
    (hbound P hP (hαfin P hP)).trans_lt (hfin P hP)
  have hfar' : ∃ C : ℝ, ∀ ⦃a X α Z lam⦄, Realized K T E a X α Z lam → X ≤ C * (α + Z) := by
    refine ⟨D, ?_⟩
    rintro _ _ _ _ _ ⟨P, hP, rfl, rfl, rfl, rfl, rfl⟩
    have h := ENNReal.toReal_mono (hfin P hP).ne (hbound P hP (hαfin P hP))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
      ENNReal.toReal_add (hαfin P hP).ne (Z_lt_top hP).ne] at h
  obtain ⟨a₁, C, ε, ha₁, hC, hε, _, hlim, hest⟩ :=
    Linear.proposition7 (Realized K T E)
      (by
        rintro _ _ _ _ _ ⟨P, _, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩)
      (by
        rintro _ _ _ _ _ ⟨P, hP, _, _, _, _, rfl⟩
        exact hP.2.1)
      (realized_scale hscale) hfar' (realized_compact hcompact hαfin hXfin)
  refine ⟨a₁, C, ε, ha₁, hC, hε, hlim, ?_⟩
  intro P hP ha
  have hR : Realized K T E P.a (P.X K).toReal (P.α K).toReal (P.Z K).toReal P.lam :=
    ⟨P, hP, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h, hzero⟩ := hest hP.1.1 ha hR
  constructor
  · rw [← mul_add] at h
    have hx := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_toReal (hXfin P hP).ne, ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hP.2.1.1,
      ENNReal.ofReal_toReal (Z_lt_top hP).ne] at hx
  · intro hZ
    exact (ENNReal.le_ofReal_iff_toReal_le (hXfin P hP).ne (hε P.a)).mpr
      (hzero (by rw [hZ, ENNReal.toReal_zero]))

end Finn.LinearApply
