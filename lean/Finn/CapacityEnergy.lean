-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Capacity
public import Finn.Adjoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Finn.Capacity

/-- A time-independent cutoff and a time-dependent stream function. -/
structure Cut where
  χ : Plane → ℝ
  ψ : ℝ → Plane → ℝ

def Cut.phi (P : Cut) : Flow :=
  fun s => Geometry.streamVelocity (P.χ * P.ψ s)

def Cut.error (P : Cut) (u : Flow) : Flow := u - P.phi

/-- Stream representation of the actual free flow, with the normalization at
the origin used in the logarithmic cutoff estimate. Time derivatives are only
required almost everywhere, to allow jumps of the drift. -/
structure Cut.Valid (P : Cut) (a k : ℝ) (u : Flow) : Prop where
  smooth : ContDiff ℝ ∞ P.χ
  inner : ∀ y ∈ disk a, P.χ y = 0
  outer : ∀ y, Real.sqrt a ≤ radius y → P.χ y = 1
  spatial : ∀ s ∈ Icc 0 k, ContDiff ℝ ∞ (P.ψ s)
  normalized : ∀ s ∈ Icc 0 k, P.ψ s 0 = 0
  represents : ∀ s ∈ Icc 0 k, Geometry.streamVelocity (P.ψ s) = u s
  time : ∀ y, ∃ L, LipschitzOnWith L (fun s => P.error u s y) (Icc 0 k)
  deriv : ∀ᵐ s ∂volume.restrict (Ioo 0 k),
    ∀ y, DifferentiableAt ℝ (fun r => P.error u r y) s

/-- Pointwise inputs, including each column of the spatial gradient. -/
structure Bounds (a k C : ℝ) (e : Flow) : Prop where
  value : ∀ s ∈ Icc 0 k, ∀ y, ‖e s y‖ ≤ C * profile a y
  spatial : ∀ s ∈ Icc 0 k, ∀ i y, ‖Dx i (e s) y‖ ≤ C * profile a y
  time : ∀ᵐ s ∂volume.restrict (Ioo 0 k),
    ∀ y, ‖deriv (fun r => e r y) s‖ ≤ C * profile a y

/-- Local smooth estimates on the free flow and its cutoff. There is no
exterior evolution in this hypothesis. -/
def Cutoffs : Prop :=
  ∀ g : Field, SmoothTest {0}ᶜ g → (∀ y, divV g y = 0) → ∀ k : ℝ, 0 < k →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ h, MeasurableSpeed h → ∀ t : ℝ,
      ∃ P : Cut, P.Valid a k (fun s => freeAdjoint h t s g) ∧
        Bounds a k C (P.error (fun s => freeAdjoint h t s g))

/-- Squared space-time L² costs of the time derivative and of the two
divergence-form terms in the equation for the difference. -/
def forcing (Ω : Set Plane) (h : Speed) (t τ : ℝ) (e : Flow) : ℝ≥0∞ :=
  ∫⁻ s in Ioo 0 τ, ∫⁻ y in Ω,
    ‖deriv (fun r => e r y) s‖ₑ ^ 2 + ‖Dx 0 (e s) y‖ₑ ^ 2 +
      ‖Dx 1 (e s) y‖ₑ ^ 2 + ‖h (t - s) • e s y‖ₑ ^ 2

/-- The one-time inequality compares the actual adjoint with the truncated
stream velocity. No norm of the difference of the two flows is an input. -/
def EnergyAt (K : Set Plane) (T : Evolution) (a : ℝ) (h : Speed) (t : ℝ)
    (g : Field) (P : Cut) (B τ : ℝ) : Prop :=
  let Ω := exterior K a
  eLpNorm (T.adjoint a h t (t-τ) g - P.phi τ) 2 (dx Ω) ^ 2 ≤
    ENNReal.ofReal B * (eLpNorm (g - P.phi 0) 2 (dx Ω) ^ 2 +
      forcing Ω h t τ (P.error (fun s => freeAdjoint h t s g)))

/-- Textbook forced energy estimate on the fluid domain, for a comparison
field vanishing near the obstacle. The coefficient can depend on the window.
The initial mismatch and forcing are computed from the same cutoff. -/
def ExteriorEnergy (K : Set Plane) (T : Evolution) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ B : ℝ, 0 ≤ B ∧
    ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ g : Field,
    SmoothTest (exterior K a) g → (∀ y, divV g y = 0) → ∀ P : Cut,
    P.Valid a k (fun s => freeAdjoint h t s g) → ∀ τ ∈ Icc 0 k,
      EnergyAt K T a h t g P B τ

variable {K Ω : Set Plane} {T : Evolution} {h : Speed} {g : Field} {P : Cut}
  {a k t τ C : ℝ} {u e : Flow}

theorem Cut.phi_eq (P : Cut) (u : Flow) : P.phi = u - P.error u := by
  rw [Cut.error, sub_sub_cancel]

theorem Cut.Valid.smooth_phi (hP : P.Valid a k u) (hτ : τ ∈ Icc 0 k) :
    ContDiff ℝ ∞ (P.phi τ) :=
  Geometry.smooth_streamVelocity (hP.smooth.mul (hP.spatial τ hτ))

theorem Cut.Valid.solenoidal (hP : P.Valid a k u) (hτ : τ ∈ Icc 0 k) (y : Plane) :
    divV (P.phi τ) y = 0 :=
  Geometry.divV_streamVelocity (hP.smooth.mul (hP.spatial τ hτ)) y

theorem Cut.Valid.smooth_error (hP : P.Valid a k u) (hτ : τ ∈ Icc 0 k) :
    ContDiff ℝ ∞ (P.error u τ) := by
  change ContDiff ℝ ∞ (u τ - P.phi τ)
  rw [← hP.represents τ hτ]
  exact (Geometry.smooth_streamVelocity (hP.spatial τ hτ)).sub (hP.smooth_phi hτ)

/-- Vanishing holds on an open neighborhood, even before restricting to the fluid. -/
theorem Cut.Valid.zero_disk (hP : P.Valid a k u) (τ : ℝ) (y : Plane) (hy : y ∈ disk a) :
    P.phi τ y = 0 := by
  have hopen : IsOpen (disk a) := isOpen_lt (by unfold radius; fun_prop) continuous_const
  have hzero : P.χ * P.ψ τ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    simp [hP.inner z hz]
  ext i
  fin_cases i <;> simp [Cut.phi, Geometry.streamVelocity, Dx, hzero.fderiv_eq]

theorem body_subset_disk (hK : Body K) (ha : 0 < a) :
    (exterior K a)ᶜ ⊆ disk a := by
  rw [exterior, compl_compl]
  rintro _ ⟨z, hz, rfl⟩
  have hz' : radius z < 1 := hK.2.1 hz
  have hs : radius (a • z) = a * radius z := by
    simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add]
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  change radius (a • z) < a
  rw [hs]
  exact mul_lt_of_lt_one_right ha hz'

/-- Transport the discrepancy to the whole plane, using the same comparison
field on both sides of the boundary. -/
theorem Cut.Valid.norm_difference (hP : P.Valid a k u) (hK : Body K) (ha : 0 < a)
    (T : Evolution) (h : Speed) (t τ : ℝ) (g : Field) :
    eLpNorm (adjointExt K T a h t τ g - P.phi τ) 2 volume =
      eLpNorm (T.adjoint a h t (t-τ) g - P.phi τ) 2 (dx (exterior K a)) := by
  have hm : MeasurableSet (exterior K a) :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.measurableSet.compl
  have he : adjointExt K T a h t τ g - P.phi τ =
      (exterior K a).indicator (T.adjoint a h t (t-τ) g - P.phi τ) := by
    funext y
    by_cases hy : y ∈ exterior K a
    · simp [adjointExt, hy]
    · simp [adjointExt, hy, hP.zero_disk τ y (body_subset_disk hK ha hy)]
  rw [he]
  exact eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet

private theorem sq_le_profile (hC : 0 ≤ C) {v : Vec} {y : Plane}
    (hv : ‖v‖ ≤ C * profile a y) :
    ‖v‖ₑ ^ 2 ≤ ENNReal.ofReal C ^ 2 * ENNReal.ofReal (profile a y) ^ 2 := by
  rw [← mul_pow, ← ENNReal.ofReal_mul hC, ← ofReal_norm]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hv) 2

/-- A uniform squared L² bound for the error at every time including zero. -/
theorem Bounds.norm_sq (hb : Bounds a k C e) (hC : 0 ≤ C) (hτ : τ ∈ Icc 0 k)
    (hm : AEStronglyMeasurable (e τ) volume) :
    eLpNorm (e τ) 2 volume ^ 2 ≤ ENNReal.ofReal C ^ 2 * mass a := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by finiteness) hm,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, mass,
    ← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono fun y => by
    rw [ENNReal.rpow_two]
    exact sq_le_profile hC (hb.value τ hτ y)

/-- Integrate all four terms. The drift costs at most one further copy of
the squared velocity error. Only the time derivative needs an a.e. bound. -/
theorem Bounds.forcing_le (hb : Bounds a k C e) (hC : 0 ≤ C)
    (hh : MeasurableSpeed h) (hτ : τ ∈ Icc 0 k) (Ω : Set Plane) (t : ℝ) :
    forcing Ω h t τ e ≤ 4 * ENNReal.ofReal C ^ 2 * mass a * ENNReal.ofReal k := by
  unfold forcing
  refine (lintegral_mono_set (Ioo_subset_Ioo_right hτ.2)).trans ?_
  calc
    _ ≤ ∫⁻ _s in Ioo 0 k, 4 * ENNReal.ofReal C ^ 2 * mass a := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hb.time] with s hs hd
      have hs' := Ioo_subset_Icc_self hs
      rw [mass, ← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono' Measure.restrict_le_self fun y => ?_
      have he : ‖h (t - s) • e s y‖ ≤ C * profile a y := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hh.2 _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hh.2 _).2).trans (hb.value s hs' y)
      refine (add_le_add (add_le_add (add_le_add (sq_le_profile hC (hd y))
        (sq_le_profile hC (hb.spatial s hs' 0 y)))
        (sq_le_profile hC (hb.spatial s hs' 1 y))) (sq_le_profile hC he)).trans_eq ?_
      ring
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]

variable {B : ℝ}

/-- The two summands are the square roots of the forced energy bound and
the spatial error bound. -/
def rate (B C k a : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal B * (1 + 4 * ENNReal.ofReal k) * ENNReal.ofReal C ^ 2 *
    mass a) ^ (1 / 2 : ℝ) + (ENNReal.ofReal C ^ 2 * mass a) ^ (1 / 2 : ℝ)

theorem rate_tendsto (hm : SmallMass) (B C k : ℝ) :
    Tendsto (rate B C k) (𝓝[>] 0) (𝓝 0) := by
  have hf (A : ℝ≥0∞) (hA : A ≠ ⊤) :
      Tendsto (fun a => (A * mass a) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.Tendsto.const_mul hm (Or.inr hA)).ennrpow_const (1 / 2)
    simpa only [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h
  have h := (hf (ENNReal.ofReal B * (1 + 4 * ENNReal.ofReal k) * ENNReal.ofReal C ^ 2)
    (by finiteness)).add (hf (ENNReal.ofReal C ^ 2) (by finiteness))
  rw [zero_add] at h
  exact h

private theorem le_sqrt_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) :
    x ≤ y ^ (1 / 2 : ℝ) := by
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h'

/-- A quantitative comparison at a single time. At time zero the mismatch
is exactly the cutoff error restricted to the exterior. -/
theorem comparison (hK : Body K) (ha : 0 < a) (hh : MeasurableSpeed h)
    (hτ : τ ∈ Icc 0 k) (hC : 0 ≤ C)
    (hP : P.Valid a k (fun s => freeAdjoint h t s g))
    (hb : Bounds a k C (P.error (fun s => freeAdjoint h t s g)))
    (he : EnergyAt K T a h t g P B τ) :
    eLpNorm (adjointExt K T a h t τ g - freeAdjoint h t τ g) 2 volume ≤ rate B C k a := by
  let u := fun s => freeAdjoint h t s g
  have herr (s : ℝ) (hs : s ∈ Icc 0 k) :
      eLpNorm (P.error u s) 2 volume ^ 2 ≤ ENNReal.ofReal C ^ 2 * mass a :=
    hb.norm_sq hC hs (hP.smooth_error hs).continuous.aestronglyMeasurable
  have hinit : eLpNorm (g - P.phi 0) 2 (dx (exterior K a)) ^ 2 ≤
      ENNReal.ofReal C ^ 2 * mass a := by
    have heq : g - P.phi 0 = P.error u 0 := by
      funext y
      simp [Cut.error, u, freeAdjoint]
    rw [heq]
    exact (pow_le_pow_left₀ bot_le (eLpNorm_mono_measure _ Measure.restrict_le_self) 2).trans
      (herr 0 ⟨le_rfl, hτ.1.trans hτ.2⟩)
  have hdiff : eLpNorm (adjointExt K T a h t τ g - P.phi τ) 2 volume ^ 2 ≤
      ENNReal.ofReal B * (1 + 4 * ENNReal.ofReal k) * ENNReal.ofReal C ^ 2 * mass a := by
    rw [hP.norm_difference hK ha]
    unfold EnergyAt at he
    refine he.trans ((mul_le_mul_right (add_le_add hinit
      (hb.forcing_le hC hh hτ (exterior K a) t)) _).trans_eq ?_)
    ring
  have heq : adjointExt K T a h t τ g - freeAdjoint h t τ g =
      (adjointExt K T a h t τ g - P.phi τ) - P.error u τ := by
    change _ - u τ = _ - (u τ - P.phi τ)
    abel
  rw [heq]
  exact (eLpNorm_sub_le (by norm_num)).trans
    (add_le_add (le_sqrt_of_sq_le hdiff) (le_sqrt_of_sq_le (herr τ hτ)))

/-- A single modulus works for all measurable speeds, all terminal times and
all lags on the prescribed window. -/
theorem uniformL2 (hK : Body K) (hc : Cutoffs) (he : ExteriorEnergy K T)
    (hg : SmoothTest {0}ᶜ g) (hdiv : ∀ y, divV g y = 0) (hk : 0 < k) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ τ ∈ Icc 0 k,
        eLpNorm (adjointExt K T a h t τ g - freeAdjoint h t τ g) 2 volume ≤ rate B C k a := by
  obtain ⟨C, hC, hcut⟩ := hc g hg hdiv k hk
  obtain ⟨B, hB, henergy⟩ := he k hk
  refine ⟨B, C, hB, hC, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/4),
    (Adjoint.eventually_exterior hK hg).filter_mono nhdsWithin_le_nhds, hcut] with a ha hs hP
  intro h hh t τ hτ
  obtain ⟨P, hvalid, hb⟩ := hP h hh t
  exact comparison hK ha.1 hh hτ hC hvalid hb
    (henergy a ha h hh t g ⟨hg.1, hg.2.1, hs⟩ hdiv P hvalid τ hτ)

/-- Uniform convergence in L², with no selection of times or subsequences. -/
theorem tendsto_L2 (hK : Body K) (hm : SmallMass) (hc : Cutoffs) (he : ExteriorEnergy K T)
    (hg : SmoothTest {0}ᶜ g) (hdiv : ∀ y, divV g y = 0) (hk : 0 < k) :
    Tendsto (fun a => ⨆ h, ⨆ _ : MeasurableSpeed h, ⨆ t : ℝ, ⨆ τ ∈ Icc 0 k,
      eLpNorm (adjointExt K T a h t τ g - freeAdjoint h t τ g) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, C, _, _, hb⟩ := uniformL2 hK hc he hg hdiv hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rate_tendsto hm B C k) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hb] with a ha
  exact iSup_le fun h => iSup_le fun hh => iSup_le fun t =>
    iSup₂_le fun τ hτ => ha h hh t τ hτ

/-- Interpolation is also uniform in the drift and observation time.
Only pointwise norm estimates from Lemma 2 and the free heat contraction
are needed in addition to the L² comparison. -/
theorem tendsto_four_thirds (hK : Body K) (hw : Window K T) (hd : Adjoint.Diagonal K T)
    (hm : SmallMass) (hc : Cutoffs) (he : ExteriorEnergy K T)
    (hg : SmoothTest {0}ᶜ g) (hdiv : ∀ y, divV g y = 0) (hk : 0 < k) :
    Tendsto (fun a => ⨆ h, ⨆ _ : MeasurableSpeed h, ⨆ t : ℝ, ⨆ τ ∈ Icc 0 k,
      eLpNorm (adjointExt K T a h t τ g - freeAdjoint h t τ g) (4/3) volume)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, hD, hd₁⟩ := Adjoint.exterior_bound hK hw hd hk hg hdiv
  obtain ⟨E, hE, hd₂⟩ := Adjoint.freeBound g hg k hk
  have hp : (1 : ℝ≥0∞) ≤ 6/5 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have hfinite : (D + E) ^ (3/4 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.mpr ⟨hD, hE⟩).ne
  have hlim := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hfinite.ne
    (by norm_num : (0 : ℝ) < 1/4)).comp (tendsto_L2 hK hm hc he hg hdiv hk)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/4),
    (Adjoint.eventually_exterior hK hg).filter_mono nhdsWithin_le_nhds] with a ha hs
  refine iSup_le fun h => iSup_le fun hh => iSup_le fun t => iSup₂_le fun τ hτ => ?_
  have hb : eLpNorm (adjointExt K T a h t τ g - freeAdjoint h t τ g) (6/5) volume ≤ D + E :=
    (eLpNorm_sub_le hp).trans (add_le_add (hd₁ a ha hs h hh t τ hτ) (hd₂ h hh t τ hτ))
  have hmeas := aestronglyMeasurable_of_eLpNorm_lt_top
    (hb.trans_lt (ENNReal.add_lt_top.mpr ⟨hD, hE⟩))
  refine (Vanish.interpolate _ hmeas).trans ?_
  rw [Function.comp_apply]
  refine mul_le_mul' (ENNReal.rpow_le_rpow hb (by norm_num))
    (ENNReal.rpow_le_rpow ?_ (by norm_num))
  exact le_iSup_of_le h <| le_iSup_of_le hh <| le_iSup_of_le t <| le_iSup₂_of_le τ hτ le_rfl

/-- Lemma 3 by direct comparison. Monotonicity of each drift is used only
to supply measurability. No compactness or limiting energy input is used. -/
theorem vanishingBody (hK : Body K) (hw : Window K T) (hd : Adjoint.Diagonal K T)
    (hm : SmallMass) (hc : Cutoffs) (he : ExteriorEnergy K T) : VanishingBody K T := by
  rintro a h t g k ⟨ha, hh, hg, hdiv, hk⟩
  have hlim := (tendsto_four_thirds hK hw hd hm hc he hg hdiv hk).comp ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => ?_
  have hs : MeasurableSpeed (h n) := ⟨(hh n).1.measurable, (hh n).2⟩
  exact le_iSup_of_le (h n) <| le_iSup_of_le hs <| le_iSup_of_le (t n) le_rfl

end Finn.Capacity
