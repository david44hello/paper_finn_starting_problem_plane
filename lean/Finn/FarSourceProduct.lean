-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceFamilies

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FarSource
open Vorticity

/-! Product-measure version of the L² bounds, once the spatial operators
have been chosen to preserve joint measurability. -/

abbrev cylinder (T : ℝ) : Measure ST := (volume.restrict (Ioo 0 T)).prod volume

theorem mixedTwo_eq {T : ℝ} {f : ℝ → Scalar} (hf : Joint (Ioo 0 T) f) :
    mixedTwo T f = eLpNorm (Function.uncurry f) 2 (cylinder T) := by
  have he : (∫⁻ s in Ioo 0 T, eLpNorm (f s) 2 volume ^ 2) =
      ∫⁻ x, ‖Function.uncurry f x‖ₑ ^ 2 ∂cylinder T := by
    rw [cylinder, lintegral_prod _ (hf.eNorm.pow_const (2 : ℕ))]
    refine lintegral_congr_ae ?_
    filter_upwards [hf.prodMk_left] with s hs
    have hs' := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hs
    norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hs'
    exact hs'
  rw [mixedTwo, he]
  simpa using (eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hf).symm

structure ProductBound (T : ℝ) (f : ℝ → Scalar) (A : ℝ≥0∞) : Prop where
  mem : MemLp (Function.uncurry f) 2 (cylinder T)
  le : eLpNorm (Function.uncurry f) 2 (cylinder T) ≤ A

theorem product_bound {T : ℝ} {f : ℝ → Scalar} {A : ℝ≥0∞}
    (hf : Joint (Ioo 0 T) f) (he : mixedTwo T f ≤ A) (ha : A < ⊤) :
    ProductBound T f A := by
  rw [mixedTwo_eq hf] at he
  exact ⟨(memLp_iff_eLpNorm_of_pos zero_lt_two).mpr (he.trans_lt ha), he⟩

theorem EnergyBounds.product {K : Set Plane} {P : EnergyData} {C : ℝ≥0∞}
    {u : Flow} {c : Coefficients} (hc : EnergyBounds K P c C) (hp : P.Valid K)
    (hC : C < ⊤) (hj : JointResult (Ioo 0 P.T) u c) :
    ProductBound P.T c.error (C * localMass (exterior K P.a) P.z P.T ^ (1/2 : ℝ)) ∧
    (∀ i j, ProductBound P.T (c.second i j)
      (C * localMass (exterior K P.a) P.z P.T ^ (1/2 : ℝ))) ∧
    ∀ i, ProductBound P.T (c.first i) (C * Split.size K P) := by
  have hl := Disc.localMass_lt_top hp.2.2.2.2.2.1
  have hb : Split.budget K P < ⊤ := Disc.inputMass_lt_top hp.2.2.2.1.1 hp.2.2.2.2.1
  have hv := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hl.ne
  have hs : Split.size K P < ⊤ := ENNReal.add_lt_top.mpr
    ⟨hv, ENNReal.rpow_lt_top_of_nonneg (by norm_num) hb.ne⟩
  obtain ⟨he, h₂, h₁⟩ := hc.mixed hp hC
  exact ⟨product_bound hj.error he (ENNReal.mul_lt_top hC hv),
    fun i j => product_bound (hj.second i j) (h₂ i j) (ENNReal.mul_lt_top hC hv),
    fun i => product_bound (hj.first i) (h₁ i) (ENNReal.mul_lt_top hC hs)⟩

end Finn.FarSource
