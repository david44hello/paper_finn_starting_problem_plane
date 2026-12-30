-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneAverage
public import Finn.PlaneIdentify
public import Finn.HeatPair

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneForce

open Vorticity Adjoint FarSource PlaneUnique Finn.Representation

/-! Identification of the finite-time vector representations in Lemmas
5 and 9. The equation is tested first, then equal curls and the two
divergence conditions identify the velocities on the whole plane. -/

variable {s t r : ℝ} {h : Speed} {w : Flow} {c : Coefficients}
  {p q d : ℝ≥0∞} {g : Scalar}

theorem lag_integral (hst : s < t) (F : ℝ → ℝ) :
    (∫ u in Ioo s t, F (t-u)) = ∫ τ in Ioo 0 (t-s), F τ := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hst.le,
    intervalIntegral.integral_comp_sub_left F t, sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hst.le), integral_Ioc_eq_integral_Ioo]

theorem Problem.propagation [p.HolderTriple d 1] (P : Problem s t p q h w c)
    (hg : SmoothTest univ g) :
    (∫ y, curlTerm (w t y) g y) =
      (∫ z, ∫ y, curlTerm
        (heatDensity (t-s) (y - (z + (distance h t (t-s),0))) • w s z) g y) +
      ∫ τ in Ioo 0 (t-s), ∫ z, PlaneEnergy.sourceTest h c t g τ z := by
  have hi := average_initial (q := d) (sub_pos.mpr P.lt)
    (FreeLift.displacement h t s,0) hg (P.velocity s (left_mem_Icc.mpr P.lt.le))
  have ht := HeatPair.duhamel (P.data hg)
  have hm : M w g t 0 = ∫ y, curlTerm (w t y) g y := by simp [M]
  have hd : distance h t (t-s) = FreeLift.displacement h t s := by
    simp [distance, FreeLift.displacement]
  rw [← hm,hd,hi,← lag_integral P.lt (fun τ => ∫ z, PlaneEnergy.sourceTest h c t g τ z)]
  exact ht.trans (congrArg (_ + ·) (integral_congr_ae (P.load.average_source hg h)).symm)

/-- Every terminal time of the L⁴ history and every positive lag. -/
theorem linearLaw : WholeLinear.Law := by
  intro I h w c hd t ht r hr
  have P := linear hd ht (show t-r < t from sub_lt_self _ hr)
  have : ENNReal.HolderTriple 4 (4/3) 1 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  apply PlaneLinear.formula_of_ae_eq hd ht hr
  apply ae_eq_of_curl (by norm_num) (by norm_num) (hd.velocity t ht).1
    (PlaneLinear.rhs_memLp hd ht hr) (hd.velocity t ht).2
    (PlaneIdentify.linear_solenoidal hd ht hr)
  intro g hg
  rw [PlaneIdentify.linear_curl hd ht hr hg]
  simpa only [sub_sub_cancel] using P.propagation (d := 4/3) hg

/-- In the energy class one exceptional set in time works for all
the tests before recovering the spatial a.e. equality. -/
theorem energyLaw : WholeEnergy.Law := by
  intro T h w c hd
  filter_upwards [PlaneEnergy.convergence hd,ae_restrict_mem measurableSet_Ioo] with t hc ht
  have P := energy hd ht
  have hu := hd.velocity t (Ioo_subset_Icc_self ht)
  change w t =ᵐ[volume] PlaneEnergy.rhs T h w c t
  apply ae_eq_of_curl one_le_two (by norm_num) hu.1 hc.memLp hu.2
    (PlaneIdentify.energy_solenoidal hd ht hc)
  intro g hg
  rw [(hc.curl_test hd.start hg).2.2]
  simpa only [sub_zero,PlaneEnergy.heatTest] using P.propagation (d := 2) hg

end Finn.PlaneForce
