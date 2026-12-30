-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Scale
public import Finn.TestedSpace

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Finn

/-! Proposition 7 rescales the velocity, stress and boundary amplitude together.
The drive and its Stieltjes measure stay fixed. -/

variable {K : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}

private theorem scale_z (P : Trajectory) (E : Field) (c r : ℝ) :
    (P.scale c).z E r = c • P.z E r := by
  simp only [Trajectory.z, Trajectory.scale, Pi.smul_apply, smul_add, smul_smul, mul_assoc]

private theorem scale_admissible (hP : P.Admissible) (c : ℝ) :
    (P.scale c).Admissible := by
  refine ⟨hP.1, ?_⟩
  rcases hP.2 with h | ⟨b, hb, hrest⟩
  · exact Or.inl h
  · refine Or.inr ⟨b, hb, fun t ht => ?_⟩
    obtain ⟨hv, hF⟩ := hrest t ht
    simp only [Trajectory.scale, Pi.smul_apply, hv, hF, smul_zero, and_self]

private theorem scale_solenoidal {Ω : Set Plane} {u : Field} (hu : Solenoidal Ω u) (c : ℝ) :
    Solenoidal Ω (c • u) := by
  intro φ hφ
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    integral_const_mul, hu φ hφ, mul_zero]

private theorem scale_sizeZ (Ω : Set Plane) (F : Force) {c : ℝ} (hc : 0 ≤ c) :
    sizeZ Ω (c • F) = ‖c‖ₑ * sizeZ Ω F := by
  have hsize : (fun y => matrixSize ((c • F) y)) = c • (fun y => matrixSize (F y)) := by
    funext y
    simp only [matrixSize, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc,
      mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, smul_eq_mul]
  unfold sizeZ
  rw [hsize, zSlice_smul]

private theorem scale_pairing (Ω : Set Plane) (u φ : Field) (c : ℝ) :
    pairing Ω (c • u) φ = c * pairing Ω u φ := by
  simp only [pairing, Pi.smul_apply, real_inner_smul_left]
  exact integral_smul c (fun y => inner ℝ (u y) (φ y))

/-- Positive scaling of the three exterior operators on their input spaces.
Only positive lags, velocities with zero normal trace, and equality in
the fluid almost everywhere enter this assertion. -/
structure Homogeneity (K : Set Plane) (T : Evolution) : Prop where
  forward : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t, s < t →
    ∀ c : ℝ, 0 < c → ∀ u, MemLp u 4 (dx (exterior K a)) → Solenoidal (exterior K a) u →
      T.forward a h t s (c • u) =ᵐ[dx (exterior K a)] c • T.forward a h t s u
  projected : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t, s < t →
    ∀ c : ℝ, 0 < c → ∀ u, MemLp u 2 (dx (exterior K a)) →
      T.projected a h t s (c • u) =ᵐ[dx (exterior K a)] c • T.projected a h t s u
  divergence : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ s t, s < t →
    ∀ c : ℝ, 0 < c → ∀ F, MemLp F 2 (dx (exterior K a)) →
      T.divergence a h t s (c • F) =ᵐ[dx (exterior K a)] c • T.divergence a h t s F

theorem pairing_congr {Ω : Set Plane} {v u : Field} (φ : Field)
    (he : v =ᵐ[dx Ω] u) : pairing Ω v φ = pairing Ω u φ :=
  integral_congr_ae (he.mono fun x hx => congrArg (fun z => inner ℝ z (φ x)) hx)

private theorem scale_duhamel (hE : Lift E) (hl : Homogeneity K T)
    (hp : P.Solution K T E) {c : ℝ} (hc : 0 < c) :
    (P.scale c).Duhamel K T E := by
  intro s hs t ht hst φ hφ L f g
  obtain ⟨hf,hg,heq⟩ := hp.2.2.2.2.2.2.2.2 s hs t ht hst φ hφ
  have hh : MeasurableSpeed P.h := ⟨P.h.mono'.measurable, Weak.drive_bounds hp.2.2.1⟩
  have fwd := hl.forward _ hp.1 _ hh s t hst c hc _ (Tested.z_memLp hE hp hs)
    (hp.2.2.2.2.2.1 s hs)
  let Ω := exterior K P.a
  let f₀ := fun r => pairing Ω (T.divergence P.a P.h t r (P.F r) +
    T.projected P.a P.h t r (Weak.source P E r)) φ
  let g₀ := fun r => pairing Ω (T.projected P.a P.h t r (P.lam • E)) φ
  have ef : f =ᵐ[volume.restrict (Ioo s t)] fun r => c * f₀ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Tested.stress_memLp_ae hp ht s] with r hr hF
    have h1 := hl.divergence _ hp.1 _ hh r t hr.2 c hc _ hF
    have h2 := hl.projected _ hp.1 _ hh r t hr.2 c hc _
      ((Tested.source_memLp hE P r).restrict Ω)
    have hsource : (c * P.lam * P.h r ^ 2) • Dx 0 E - (c * P.lam * P.h r) • lap E =
        c • Weak.source P E r := by simp [Weak.source, smul_sub, smul_smul, mul_assoc]
    simp only [f, L, Trajectory.scale, Pi.smul_apply, hsource, f₀, ← scale_pairing, smul_add]
    exact pairing_congr φ (h1.add h2)
  have eg : g =ᵐ[P.h.measure.restrict (Ioo s t)] fun r => c * g₀ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h2 := hl.projected _ hp.1 _ hh r t hr.2 c hc _
      (((Tested.lift_memLp hE).const_smul P.lam).restrict Ω)
    simp only [g, L, Trajectory.scale, mul_smul c P.lam E, g₀, ← scale_pairing]
    exact pairing_congr φ h2
  refine ⟨(Integrable.const_mul hf c).congr ef.symm,
    (Integrable.const_mul hg c).congr eg.symm, ?_⟩
  rw [scale_z, scale_z]
  simp only [L, Trajectory.scale, pairing_congr φ fwd, scale_pairing]
  rw [integral_congr_ae ef, integral_congr_ae eg, integral_const_mul, integral_const_mul]
  rw [← mul_add, ← mul_add]
  exact congrArg (c * ·) heq

/-- Homogeneity of the three evolution operators in the mild equation suffices
for the normalization in Proposition 7. -/
theorem scaling_of_homogeneous (hE : Lift E) (hl : Homogeneity K T) : Scaling K T E := by
  rintro P hp c hc hbound
  have hD := scale_duhamel hE hl hp hc
  obtain ⟨ha, hlam, hadm, hv, hF, hsol, h4, hZ, _⟩ := hp
  refine ⟨ha, ⟨mul_nonneg hc.le hlam.1, hbound⟩, scale_admissible hadm c,
    hv.const_smul c, hF.const_smul c, ?_, ?_, ?_,
    hD⟩
  · intro t ht
    rw [scale_z]
    exact scale_solenoidal (hsol t ht) c
  · simp only [Trajectory.scale, Pi.smul_apply, eLpNorm_const_smul, ← ENNReal.mul_iSup]
    exact ENNReal.mul_lt_top eNorm_lt_top h4
  · simp only [Trajectory.Z, Trajectory.scale, Pi.smul_apply, scale_sizeZ _ _ hc.le,
      ← ENNReal.mul_iSup]
    exact ENNReal.mul_lt_top eNorm_lt_top hZ

end Finn
