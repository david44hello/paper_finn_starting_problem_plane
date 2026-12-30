-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SpaceTime

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Finn.Disc

/-! ## Lemma 9. Comparison with a distant disc

The three estimates below are the analytic inputs. All constants are chosen
before the energy data, so in particular they are uniform in a, h and T.
Square roots in the estimates are extended real powers, including at infinity.
-/

/-- The Euclidean unit disc B' about (0,R). -/
def remoteDisk (R : ℝ) : Set Plane := {y | radius (y - (0, R)) < 1}

/-- The space-time mass on B' of the zero extension from the fluid domain. -/
def remoteMass (Ω : Set Plane) (z : Flow) (T R : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 T, ∫⁻ y in remoteDisk R, ENNReal.ofReal (‖Ω.indicator (z t) y‖ ^ 2)

/-- The weighted far-field estimate from the decomposition of z. -/
def WakeEstimate (K : Set Plane) (C : ℝ) : Prop :=
  ∀ P : EnergyData, P.Valid K →
    let Ω := exterior K P.a
    wakeMass P.z P.T ≤ ENNReal.ofReal C *
      (localMass Ω P.z P.T ^ (1 / 2 : ℝ) + inputMass Ω P.z₀ P.f P.T ^ (1 / 2 : ℝ)) ^ 2

/-- On B' the localized terms gain a factor 1/R. -/
def RemoteEstimate (K : Set Plane) (C : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ P : EnergyData, P.Valid K → ∀ R ≥ 4,
    let Ω := exterior K P.a
    remoteMass Ω P.z P.T R ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C / R) *
      (localMass Ω P.z P.T ^ (1 / 2 : ℝ) + inputMass Ω P.z₀ P.f P.T ^ (1 / 2 : ℝ)) +
      ENNReal.ofReal (D R) * inputMass Ω P.z₀ P.f P.T ^ (1 / 2 : ℝ)

/-- Poincaré comparison after energy testing. The coefficient of the
distant norm must be independent of R. -/
def PoincareEstimate (K : Set Plane) (C : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ P : EnergyData, P.Valid K → ∀ R ≥ 4,
    let Ω := exterior K P.a
    localMass Ω P.z P.T ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (D R) * inputMass Ω P.z₀ P.f P.T ^ (1 / 2 : ℝ) +
      ENNReal.ofReal C * remoteMass Ω P.z P.T R ^ (1 / 2 : ℝ)

/-- Restrict the spatial L² norm and integrate the uniform energy bound
over the finite time interval. -/
theorem localMass_lt_top {Ω : Set Plane} {z : Flow} {T : ℝ}
    (hz : EnergyClass Ω z T) : localMass Ω z T < ⊤ := by
  let M := ⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (z t) 2 (dx Ω)
  have hM : M < ⊤ := hz.2.1
  have hm : dx (near Ω) ≤ dx Ω := Measure.restrict_mono_set volume inter_subset_left
  calc
    localMass Ω z T ≤ ∫⁻ _t in Ioo 0 T, M ^ 2 := by
      refine setLIntegral_mono measurable_const fun t ht => ?_
      have hle : eLpNorm (z t) 2 (dx Ω) ≤ M :=
        le_biSup (fun s => eLpNorm (z s) 2 (dx Ω)) (Ioo_subset_Icc_self ht)
      exact pow_le_pow_left₀ bot_le ((eLpNorm_mono_measure (z t) hm).trans hle) 2
    _ < ⊤ := by
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hM) ENNReal.ofReal_lt_top

/-- Use the L² estimates on the columns of the stress to integrate its
squared Euclidean matrix norm. -/
theorem integrable_matrixSize_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → Tensor} (hF : MemLp F 2 μ) :
    Integrable (fun x => matrixSize (F x) ^ 2) μ := by
  have hsq (x : α) : matrixSize (F x) ^ 2 = ∑ i, ‖F x i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [hsq]
  refine integrable_finsetSum _ fun i _ => ?_
  exact (memLp_two_iff_integrable_sq_norm (hF.eval i).aestronglyMeasurable).mp (hF.eval i)

/-- Tonelli identifies the iterated stress integral with the product
integral controlled by the L² assumption. -/
theorem inputMass_lt_top {Ω : Set Plane} {z₀ : Field} {f : Stress} {T : ℝ}
    (h₀ : MemLp z₀ 2 (dx Ω))
    (hf : MemLp (Function.uncurry f) 2 ((volume.restrict (Ioo 0 T)).prod (dx Ω))) :
    inputMass Ω z₀ f T < ⊤ := by
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top h₀.eLpNorm_lt_top, ?_⟩
  have hi := integrable_matrixSize_sq hf
  have h := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mp hi.2
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [lintegral_prod _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at h
  exact h

/-- Recover the extended square root from the real one only for a finite mass. -/
theorem ofReal_sqrt_toReal {x : ℝ≥0∞} (hx : x < ⊤) :
    ENNReal.ofReal (Real.sqrt x.toReal) = x ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (by norm_num), ENNReal.ofReal_toReal hx.ne]

/-- Extended-real version of the distant-disc argument. Here L, I and J are
the local, input and wake masses, and δ R is the distant L² norm.
Neither J nor δ R is assumed finite. -/
theorem absorption {Cw Cr Cp : ℝ} {Dr Dp : ℝ → ℝ}
    (hCw : 0 ≤ Cw) (hCr : 0 ≤ Cr) (hCp : 0 ≤ Cp)
    (hDr : ∀ R ≥ 4, 0 ≤ Dr R) (hDp : ∀ R ≥ 4, 0 ≤ Dp R) :
    ∃ M : ℝ, 0 < M ∧ ∀ (L I J : ℝ≥0∞) (δ : ℝ → ℝ≥0∞), L < ⊤ → I < ⊤ →
      J ≤ ENNReal.ofReal Cw * (L ^ (1 / 2 : ℝ) + I ^ (1 / 2 : ℝ)) ^ 2 →
      (∀ R ≥ 4, δ R ≤ ENNReal.ofReal (Cr / R) * (L ^ (1 / 2 : ℝ) + I ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal (Dr R) * I ^ (1 / 2 : ℝ)) →
      (∀ R ≥ 4, L ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Dp R) * I ^ (1 / 2 : ℝ) +
        ENNReal.ofReal Cp * δ R) →
      L + J ≤ ENNReal.ofReal M * I := by
  let A := 1 + Cw + Cp * Cr
  let B := fun R => Dp R + Cp * Dr R
  have hA : 0 < A := by unfold A; positivity
  have hB : ∀ R ≥ 4, 0 ≤ B R := fun R hR =>
    add_nonneg (hDp R hR) (mul_nonneg hCp (hDr R hR))
  obtain ⟨M, hM, habs⟩ := Finn.disc_absorption A hA B hB
  refine ⟨M, hM, ?_⟩
  intro L I J δ hL hI hw hr hp
  let β := Real.sqrt L.toReal
  let Q := Real.sqrt I.toReal
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hsum := add_nonneg hβ hQ
  have hβ' : ENNReal.ofReal β = L ^ (1 / 2 : ℝ) := ofReal_sqrt_toReal hL
  have hQ' : ENNReal.ofReal Q = I ^ (1 / 2 : ℝ) := ofReal_sqrt_toReal hI
  have hw' : J ≤ ENNReal.ofReal (Cw * (β + Q) ^ 2) := by
    rw [ENNReal.ofReal_mul hCw, ENNReal.ofReal_pow hsum,
      ENNReal.ofReal_add hβ hQ, hβ', hQ']
    exact hw
  have hJ : J < ⊤ := hw'.trans_lt ENNReal.ofReal_lt_top
  have hJreal : J.toReal ≤ A * (β + Q) ^ 2 := by
    have hle : Cw ≤ A := by unfold A; linarith only [mul_nonneg hCp hCr]
    exact ((ENNReal.le_ofReal_iff_toReal_le hJ.ne (by positivity)).mp hw').trans
      (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  have hbound : ∀ R ≥ 4, β ≤ B R * Q + A / R * (β + Q) := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hdr := hDr R hR
    have hdp := hDp R hR
    have hcomp : β ≤ Dp R * Q + Cp * (Cr / R * (β + Q) + Dr R * Q) := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ENNReal.ofReal_add (mul_nonneg hdp hQ) (by positivity),
        ENNReal.ofReal_mul hdp, ENNReal.ofReal_mul hCp,
        ENNReal.ofReal_add (mul_nonneg (div_nonneg hCr hRpos.le) hsum) (mul_nonneg hdr hQ),
        ENNReal.ofReal_mul (div_nonneg hCr hRpos.le), ENNReal.ofReal_mul hdr,
        ENNReal.ofReal_add hβ hQ, hβ', hQ']
      exact (hp R hR).trans (add_le_add le_rfl (mul_le_mul_right (hr R hR) _))
    have hle : Cp * Cr ≤ A := le_add_of_nonneg_left (by positivity)
    calc
      β ≤ Dp R * Q + Cp * (Cr / R * (β + Q) + Dr R * Q) := hcomp
      _ = B R * Q + (Cp * Cr) / R * (β + Q) := by unfold B; ring
      _ ≤ B R * Q + A / R * (β + Q) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hRpos.le) hsum)
  have hreal := habs β Q J.toReal hβ hQ hJreal hbound
  have hβsq : β ^ 2 = L.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hQsq : Q ^ 2 = I.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  rw [hβsq, hQsq] at hreal
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul hM.le, ENNReal.ofReal_toReal hL.ne,
    ENNReal.ofReal_toReal hJ.ne, ENNReal.ofReal_toReal hI.ne] at h
  exact h

/-- Both finiteness requirements of the absorption argument follow from
the data and the energy class in the statement of Lemma 9. -/
theorem valid_mass_lt_top {K : Set Plane} {P : EnergyData} (hP : P.Valid K) :
    localMass (exterior K P.a) P.z P.T < ⊤ ∧
    inputMass (exterior K P.a) P.z₀ P.f P.T < ⊤ := by
  obtain ⟨_, _, _, h₀, hf, hz, _⟩ := hP
  exact ⟨localMass_lt_top hz, inputMass_lt_top h₀.1 hf⟩

/-- Lemma 9 with independent constants for the three analytic inputs. -/
theorem spaceTimeEstimate_of_bounds {K : Set Plane} {Cw Cr Cp : ℝ} {Dr Dp : ℝ → ℝ}
    (hCw : 0 ≤ Cw) (hCr : 0 ≤ Cr) (hCp : 0 ≤ Cp)
    (hDr : ∀ R ≥ 4, 0 ≤ Dr R) (hDp : ∀ R ≥ 4, 0 ≤ Dp R)
    (hw : WakeEstimate K Cw) (hr : RemoteEstimate K Cr Dr)
    (hp : PoincareEstimate K Cp Dp) : SpaceTimeEstimate K := by
  obtain ⟨M, hM, h⟩ := absorption hCw hCr hCp hDr hDp
  refine ⟨M, hM, ?_⟩
  intro P hP
  obtain ⟨hL, hI⟩ := valid_mass_lt_top hP
  exact h _ _ _ (fun R => remoteMass (exterior K P.a) P.z P.T R ^ (1 / 2 : ℝ))
    hL hI (hw P hP) (hr P hP) (hp P hP)

/-- Lemma 9 with common constants C and D. Only radii R ≥ 4 are used. -/
theorem spaceTimeEstimate {K : Set Plane} {C : ℝ} {D : ℝ → ℝ}
    (hC : 0 ≤ C) (hD : ∀ R ≥ 4, 0 ≤ D R)
    (hw : WakeEstimate K C) (hr : RemoteEstimate K C D)
    (hp : PoincareEstimate K C D) : SpaceTimeEstimate K :=
  spaceTimeEstimate_of_bounds hC hC hC hD hD hw hr hp

end Finn.Disc
