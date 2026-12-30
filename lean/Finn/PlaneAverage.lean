-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlanePairing
public import Finn.PlaneEnergyBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneForce

open FarSource Vorticity Adjoint Finn.Representation

/-! Averaged sources in the two finite-interval velocity formulas. -/

def raw (c : Coefficients) (g : Scalar) (r : ℝ) (z y : Plane) : ℝ :=
  ∑ k, coeff c k r z * probe g k y

variable {s t r τ : ℝ} {p : ℝ≥0∞} {g : Scalar} {c : Coefficients} {h : Speed}

theorem raw_eq (c : Coefficients) (g : Scalar) (r : ℝ) (z y : Plane) :
    raw c g r z y = forceTerm (c.force r z) g y +
      (∑ i, c.first i r z * (-Dx i g y)) +
      (∑ i, ∑ j, c.second i j r z * Dx i (Dx j g) y) := by
  simp only [raw,Fintype.sum_sum_type,Fintype.sum_prod_type,coeff,probe,
    forceTerm,Pi.neg_apply,add_assoc]

theorem sourceTest_eq (hg : SmoothTest univ g) (hτ : 0 < τ) (z : Plane) :
    PlaneEnergy.sourceTest h c t g τ z =
      ∫ y, heatDensity τ (y - (z + (distance h t τ,0))) * raw c g (t-τ) z y := by
  let D := z + (distance h t τ,0)
  let G := fun y => heatDensity τ (y-D)
  let H := fun y => G y * forceTerm (c.force (t-τ) z) g y
  let L := fun i y => c.first i (t-τ) z * (-G y * Dx i g y)
  let Q := fun i j y => c.second i j (t-τ) z * (G y * Dx j (Dx i g) y)
  have hF := PlaneKernel.curl_divergence hτ D hg (c.force (t-τ) z)
  have hL := PlaneKernel.curl_first hτ D hg
  have hQ := PlaneKernel.curl_second hτ D hg
  have iH : Integrable H := hF.2.1
  have iL (i) : Integrable (L i) := (hL i).2.1.const_mul _
  have iQ (i j) : Integrable (Q i j) := (hQ i j).2.1.const_mul _
  have he (y) : G y * raw c g (t-τ) z y =
      (H y + (∑ i, L i y)) + ∑ i, ∑ j, Q i j y := by
    rw [raw_eq,mul_add,mul_add,Finset.mul_sum,Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_))
      (Finset.sum_congr rfl fun i _ => ?_)
    · unfold L; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Q
      rw [Dx_comm hg.1 i j]
      ring
  have h1 : Integrable (fun y => ∑ i, L i y) := integrable_finsetSum _ fun i _ => iL i
  have h2 (i) : Integrable (fun y => ∑ j, Q i j y) := integrable_finsetSum _ fun j _ => iQ i j
  have h3 : Integrable (fun y => ∑ i, ∑ j, Q i j y) :=
    integrable_finsetSum _ fun i _ => h2 i
  change _ = ∫ y, G y * raw c g (t-τ) z y
  simp_rw [he]
  erw [integral_add (iH.add h1) h3, integral_add iH h1, integral_finsetSum _ (fun i _ => iL i),
    integral_finsetSum _ (fun i _ => h2 i)]
  have hswap (i : Fin 2) : (∫ y, ∑ j, Q i j y) = ∑ j, ∫ y, Q i j y :=
    integral_finsetSum Finset.univ (fun j _ => iQ i j)
  simp_rw [hswap]
  unfold PlaneEnergy.sourceTest
  simp only [D] at hF hL hQ
  simp only [hF.2.2,fun i => (hL i).2.2,fun i j => (hQ i j).2.2,H,L,Q,G,D,integral_const_mul]

theorem Load.raw_control (hl : Load s t p c) (hg : SmoothTest univ g) :
    ∀ᵐ r ∂time s t, AEStronglyMeasurable
      (fun u : Plane × Plane => raw c g r u.2 (u.2+u.1)) (volume.prod volume) ∧
        ∃ B : ℝ, ∀ x, Integrable (integrand c g r x) ∧
          (∫ z, |integrand c g r x z|) ≤ B := by
  choose B _ hB using fun k => (hl.bound hg k).majorant
  filter_upwards [ae_all_iff.mpr hB,ae_all_iff.mpr
    (fun k => (hl.component k).aestronglyMeasurable.prodMk_left),hl.recover hg] with r hb hm hi
  refine ⟨?_,∑ k, B k r,fun x => ⟨(hi x).1,?_⟩⟩
  · refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact (hm k).comp_snd.mul ((probe_smooth hg k).1.continuous.comp
      (continuous_snd.add continuous_fst)).aestronglyMeasurable
  · let f := fun k z => coeff c k r z * probe g k (z+x)
    have hf (k) : Integrable fun z => |f k z| := (hb k x).1.abs
    refine (integral_mono (hi x).1.abs (integrable_finsetSum _ fun k _ => hf k)
      (fun z => Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [integral_finsetSum _ (fun k _ => hf k)]
    exact Finset.sum_le_sum fun k _ => (hb k x).2

theorem Load.average_source (hl : Load s t p c) (hg : SmoothTest univ g) (h : Speed) :
    ∀ᵐ r ∂time s t, (∫ z, PlaneEnergy.sourceTest h c t g (t-r) z) =
      average (t-r) (FreeLift.displacement h t r,0) (R c g r) := by
  filter_upwards [hl.raw_control hg,hl.recover hg,ae_restrict_mem measurableSet_Ioo]
    with r hraw hr hrt
  obtain ⟨hm,_,hb⟩ := hraw
  have hτ := sub_pos.mpr hrt.2
  have hd : distance h t (t-r) = FreeLift.displacement h t r := by
    simp [distance,FreeLift.displacement]
  simp_rw [sourceTest_eq hg hτ,hd,sub_sub_cancel]
  refine (exchange hτ _ (raw c g r) hm hb).trans ?_
  exact congrArg (average _ _) (funext fun x => (hr x).2)

end Finn.PlaneForce
