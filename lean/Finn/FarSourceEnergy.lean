-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceLinear
public import Finn.ExtensionLocal
public import Finn.ExtensionSource
public import Finn.ShiftDrift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Lemma 9. Here the forcing norm is the Euclidean matrix norm of the
energy data. The time profiles are exactly those of Finn.Extension. -/

variable {K : Set Plane} {P : EnergyData} {ζ ρ : Scalar} {ψ : ℝ → Scalar}
  {B : Flow} {s D : ℝ} {S C : ℝ≥0∞}

theorem two_two : Exponents 2 2 := by constructor <;> norm_num

theorem energy_velocity (hp : P.Valid K) (hs : s ∈ Icc 0 P.T) :
    MemLp (P.z s) 2 (dx (exterior K P.a)) :=
  (memLp_iff_eLpNorm_of_pos zero_lt_two).mpr
    ((le_biSup (fun t => eLpNorm (P.z t) 2 (dx (exterior K P.a))) hs).trans_lt
      hp.2.2.2.2.2.1.2.1)

theorem annulus_sub (hK : Body K) {a : ℝ} (ha : a ∈ Ioc 0 (1/4)) :
    annulus ⊆ exterior K a := fun _ hy => outside_exterior hK ha hy.1

theorem energy_stress (hp : P.Valid K) :
    ∀ᵐ s : ℝ, s ∈ Ioo 0 P.T → MemLp (P.f s) 2 (dx (exterior K P.a)) := by
  have : SFinite (dx (exterior K P.a)) := by unfold dx; infer_instance
  have hf := hp.2.2.2.2.1
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [← ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with s hm h
  exact (memLp_two_iff_integrable_sq_norm hm).mpr h

theorem annulus_eq (hK : Body K) (hp : P.Valid K) (hs : s ∈ Ioo 0 P.T) :
    velocityNorm 2 P.z s = Extension.annulusNorm K P s := by
  have he : Extension.annulus (exterior K P.a) = annulus :=
    inter_eq_self_of_subset_right (annulus_sub hK hp.1)
  rw [Extension.annulusNorm, indicator_of_mem hs, he]
  rfl

theorem force_eq (hs : s ∈ Ioo 0 P.T) (hf : MemLp (P.f s) 2 (dx (exterior K P.a))) :
    tensorNorm (exterior K P.a) (P.f s) 2 = Extension.forceNorm K P s := by
  have hm := (Window.matrix_memLp hf).aestronglyMeasurable
  have he (y : Plane) : ENNReal.ofReal (matrixSize (P.f s y) ^ 2) =
      ‖matrixSize (P.f s y)‖ₑ ^ 2 := by
    have hn : 0 ≤ matrixSize (P.f s y) := Real.sqrt_nonneg _
    rw [ENNReal.ofReal_pow hn, Real.eNorm_of_nonneg hn]
  rw [Extension.forceNorm, indicator_of_mem hs, tensorNorm]
  simp_rw [he]
  simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hm

theorem energy_system (hK : Body K) (hp : P.Valid K)
    (hc : Cutoff ζ D) (hr : UnitBump ρ) (b : Bogovskii 2) (hS : S < ⊤)
    (hs : ∀ s ∈ Icc 0 P.T, Potential 2 S (P.z s) (ψ s))
    (hle : cost b ρ D 2 S ≤ C) :
    System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ (primitive b ζ ρ P.h P.z P.f) 2 2 C := by
  have hsub := Measure.restrict_mono_set volume (annulus_sub hK hp.1)
  have hh (s : ℝ) (_ : s ∈ Ioo 0 P.T) : |P.h s| ≤ 1 := by
    have ha := ShiftDrift.start_range hp.2.1 s
    rw [abs_of_nonneg ha.1]
    exact ha.2
  refine (system hc hr two_two hS b hp.2.2.2.2.2.2.2.2.2 (outside_exterior hK hp.1)
    (Tested.measurable_exterior hK _) one_le_two
    (fun _ hi => energy_velocity hp (Ioo_subset_Icc_self hi)) hh (fun s hi => hs s (Ioo_subset_Icc_self hi))
    (fun _ hi => (energy_velocity hp (Ioo_subset_Icc_self hi)).mono_measure hsub) ?_).weaken hle
  filter_upwards [energy_stress hp] with s hf
  exact fun hi => ⟨(hf hi).aestronglyMeasurable.mono_measure hsub,
    (Window.matrix_memLp (hf hi)).mono_measure hsub⟩

/-- Coefficient data that can be used directly with the time profiles. -/
structure EnergyBounds (K : Set Plane) (P : EnergyData) (c : Coefficients) (C : ℝ≥0∞) : Prop where
  velocity : ∀ s ∈ Ioo 0 P.T, c.Kinematic s 2 (C * Extension.annulusNorm K P s)
  first : ∀ᵐ s : ℝ, s ∈ Ioo 0 P.T → ∀ i, Bound 2 (c.first i s) (C * Extension.profile K P s)
  forcing : ∀ᵐ s : ℝ, s ∈ Ioo 0 P.T →
    tensorNorm annulus (P.f s) 2 ≤ Extension.forceNorm K P s

theorem System.energy (hs : System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 C)
    (hK : Body K) (hp : P.Valid K) :
    EnergyBounds K P (coefficients ζ ρ P.h P.z P.f ψ B) C := by
  have hf : ∀ᵐ s : ℝ, s ∈ Ioo 0 P.T →
      tensorNorm annulus (P.f s) 2 ≤ Extension.forceNorm K P s := by
    filter_upwards [energy_stress hp] with s h
    intro hi
    rw [← force_eq hi (h hi)]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (annulus_sub hK hp.1))
  refine ⟨?_, ?_, hf⟩
  · intro s hi
    rw [← annulus_eq hK hp hi]
    have hv := hs.velocity s hi
    exact ⟨hv.error, hv.meanZero, hv.second⟩
  filter_upwards [hs.stress, hf] with s h hg
  intro hi i
  exact ((h hi).first i).weaken (mul_le_mul_right
    (add_le_add (annulus_eq hK hp hi).le (hg hi)) C)

theorem forward_eq (hz : Mask ζ) (hK : Body K) (hp : P.Valid K) (hs : s ∈ Ioo 0 P.T) :
    cutForce ζ P.f s = Extension.forward (exterior K P.a) P.T ζ P.f s := by
  funext y
  by_cases hy : y ∈ exterior K P.a
  · simp [Extension.forward, cutForce, hs, hy]
  · simp [Extension.forward, cutForce, hy, zero_off hz (outside_exterior hK hp.1) hy]

/-- Energy estimate on the initial cut velocity and correction, before
taking the inverse curl of the mean-zero scalar. -/
theorem initial (hK : Body K) (hp : P.Valid K)
    (hc : Cutoff ζ D) (hr : UnitBump ρ) (b : Bogovskii 2) (hS : S < ⊤)
    (hs : Potential 2 S (P.z 0) (ψ 0)) (hle : cost b ρ D 2 S ≤ C) :
    MemLp (cutVelocity ζ P.z ψ 0) 2 volume ∧
    eLpNorm (cutVelocity ζ P.z ψ 0) 2 volume ≤
      (1 + rotationCost ζ 2 2 S) * eLpNorm P.z₀ 2 (dx (exterior K P.a)) ∧
    VelocityBounds ζ ρ P.z ψ 0 2 (C * eLpNorm P.z₀ 2 (dx (exterior K P.a))) := by
  have h0 : P.z 0 =ᵐ[dx (exterior K P.a)] P.z₀ := hp.2.2.2.2.2.2.1
  have hv := energy_velocity hp (left_mem_Icc.mpr hp.2.2.1.le)
  have hsub := Measure.restrict_mono_set volume (annulus_sub hK hp.1)
  have ha : MemLp (P.z 0) 2 (dx annulus) := hv.mono_measure hsub
  have hm := hs.mem one_le_two hS ha
  have he := tilde_le hc.mask (outside_exterior hK hp.1) (Tested.measurable_exterior hK _)
    two_two hv hm hs
  rw [← eLpNorm_congr_ae h0, add_mul, one_mul]
  have hn := eLpNorm_mono_measure (p := 2) (P.z 0) hsub
  refine ⟨he.1, he.2.trans (add_le_add le_rfl (mul_le_mul_right hn _)), ?_⟩
  have hq := (raw_velocity hc two_two ha hm hs.poincare).correct hr one_le_two
  refine hq.weaken (le_trans ?_ (mul_le_mul hle hn (by positivity) (by positivity)))
  rw [cost, mul_assoc, mul_assoc]
  exact le_mul_of_one_le_left' le_self_add

end Finn.FarSource
