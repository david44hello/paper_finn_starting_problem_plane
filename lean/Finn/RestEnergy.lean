-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Carrier
public import Finn.EnergyUniqueDifference
public import Finn.Smoothing

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestEnergy

/-! The forcing data and linear energy equation used for the fixed point.
The trial velocities need not obey any equation. Every product lies in
the usual finite-time L² class for divergence forcing. -/

open Carrier

variable {K Ω : Set Plane} {T : Evolution} {E : Field} {a l : ℝ}
  {h : Speed} {u v : Flow} {F G : Stress}

def forceSize (Ω : Set Plane) (F : Stress) := ⨆ t, sizeZ Ω (F t)

structure Load (Ω : Set Plane) (F : Stress) : Prop where
  rest : ∀ t ≤ 0, F t = 0
  joint : AEStronglyMeasurable (Function.uncurry F) (volume.prod (dx Ω))
  local_two : ∀ k > 0, MemLp (Function.uncurry F) 2 (EnergyUnique.cylinder Ω 0 k)

structure Linear (Ω : Set Plane) (E : Field) (h : Speed) (l : ℝ)
    (F : Stress) (v : Flow) : Prop where
  rest : ∀ t ≤ 0, v t = 0
  joint : AEStronglyMeasurable (Function.uncurry v) (volume.prod (dx Ω))
  weak : WeakContinuous Ω v
  sol : ∀ t, Solenoidal Ω (v t + (l * h t) • E)
  energy : ∀ k > 0, EnergyClass Ω (fun t => v t + (l * h t) • E) k
  momentum : Momentum Ω (Ioi 0) h v F

/-- Existence in the linear variational problem with inhomogeneous boundary
data. Neither spatial smoothing nor a bound on the infinite time axis is
included. -/
def Existence (K : Set Plane) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Start h → ∀ F, Load (exterior K a) F →
    ∃ v, Linear (exterior K a) E h 1 F v

/-- The tested variation-of-constants formula, with Stieltjes forcing. -/
def Representation (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, ∀ hh : Start h, ∀ l ∈ Icc (0:ℝ) 1,
    ∀ F, Load (exterior K a) F → ∀ v, Linear (exterior K a) E h l F v →
      (whole a (drive h hh) v F l).Duhamel K T E

theorem Load.sub (hF : Load Ω F) (hG : Load Ω G) : Load Ω (F-G) :=
  ⟨by intro t ht; rw [Pi.sub_apply, hF.rest t ht, hG.rest t ht, sub_zero],
    hF.joint.sub hG.joint, fun k hk => (hF.local_two k hk).sub (hG.local_two k hk)⟩

theorem Linear.sub (hE : Lift E) (hv : Linear Ω E h 1 F v) (hu : Linear Ω E h 1 G u) :
    Linear Ω E h 0 (F-G) (v-u) := by
  have he (t : ℝ) :
      v t + (1*h t) • E - (u t + (1*h t) • E) = (v-u) t + (0*h t) • E := by simp
  refine ⟨by intro t ht; rw [Pi.sub_apply, hv.rest t ht, hu.rest t ht, sub_zero],
    hv.joint.sub hu.joint, EnergyUnique.continuous_sub hv.weak hu.weak, ?_, ?_, ?_⟩
  · intro t
    rw [← he t]
    have mem {w : Flow} {D : Stress} (hw : Linear Ω E h 1 D w) :
        Datum Ω (w t + (1*h t) • E) := by
      refine ⟨MemLp.add ?_ (((Tested.lift_memLp hE).restrict _).const_smul _), hw.sol t⟩
      rcases le_total 0 t with ht|ht
      · exact hw.weak.1 t ht
      · rw [hw.rest t ht]; exact MemLp.zero
    simpa only [neg_one_smul, ← sub_eq_add_neg] using!
      Lift.solenoidal_add_smul (mem hv) (mem hu) (-1)
  · intro k hk
    have hd := EnergyUnique.energy_sub (hv.energy k hk) (hu.energy k hk)
    simp only [Pi.sub_def, he] at hd
    exact hd
  · intro φ hφ
    obtain ⟨iv, ev⟩ := hv.momentum φ hφ
    obtain ⟨iu, eu⟩ := hu.momentum φ hφ
    have ht := integral_sub iv iu
    rw [ev, eu, sub_zero] at ht
    have hs := And.intro (iv.sub iu) ht
    simp only [Pi.sub_apply, inner_sub_left, pair, Finset.sum_sub_distrib]
    simpa only [Pi.sub_def, pair, sub_sub_sub_comm] using hs

theorem trial_four (hv : Carrier.Mem Ω v) (k : ℝ) :
    MemLp (Function.uncurry v) 4 (EnergyUnique.cylinder Ω 0 k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hm := hv.joint.mono_measure (Measure.prod_mono (Measure.restrict_le_self
    (s := Ioo (0:ℝ) k)) le_rfl)
  have hf : eLpNorm (Function.uncurry v) 4 (EnergyUnique.cylinder Ω 0 k) ^ 4 < ⊤ := by
    rw [EnergyUnique.norm_four_pow hm,
      lintegral_prod _ (hm.eNorm.pow_const (4 : ℕ))]
    have hs := hv.finite
    refine lt_of_le_of_lt (b := ∫⁻ _ in Ioo (0:ℝ) k, (4 * flowSize Ω v)^4)
      (lintegral_mono fun t => ?_) ?_
    · simp only [Function.uncurry]
      rw [← EnergyUnique.norm_four_pow (hv.slice t)]
      exact pow_le_pow_left₀ bot_le ((Smoothing.four_le_sizeX (hv.slice t)).trans
        (mul_le_mul_right (Rigidity.sizeX_le_flowSize Ω v t) _)) 4
    · rw [setLIntegral_const, Real.volume_Ioo]
      finiteness
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4 : ℝ≥0∞) ≠ 0)).mpr
    (lt_top_iff_ne_top.mpr fun he => ?_)
  rw [he] at hf
  norm_num at hf

def force (v : Flow) := negativeProduct v v

theorem force_load (hv : Carrier.Mem Ω v) : Load Ω (force v) := by
  have hc : Continuous (fun p : Vec => -(fun i : Fin 2 => p i • p)) := by fun_prop
  refine ⟨?_,hc.comp_aestronglyMeasurable hv.joint,?_⟩
  · intro t ht
    funext y i
    simp [force, negativeProduct, tensor, hv.rest t ht]
  · intro k _
    have := EnergyUnique.four_four
    have h4 := trial_four hv k
    exact memLp_pi_iff.mpr fun i => ((h4.eval_piLp i).smul (r := 2) h4).neg

theorem force_finite (hv : Carrier.Mem Ω v) : forceSize Ω (force v) < ⊤ := by
  refine lt_of_le_of_lt (iSup_le fun t => ?_) (ENNReal.mul_lt_top hv.finite hv.finite)
  change sizeZ Ω (-tensor (v t) (v t)) ≤ _
  have hneg (D : Force) : sizeZ Ω (-D) = sizeZ Ω D := by simp [sizeZ, matrixSize]
  rw [hneg]
  exact (product_estimate _ _ _).trans (mul_le_mul' (Rigidity.sizeX_le_flowSize _ v t)
    (Rigidity.sizeX_le_flowSize _ v t))

end Finn.RestEnergy
