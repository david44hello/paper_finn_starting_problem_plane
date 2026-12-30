-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceMean

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.FarSource
open Vorticity

/-! Joint measurability of the raw terms. The zero-order source and its
centering are measurable before any stream or divergence solver is used. -/

abbrev Joint {E : Type} [TopologicalSpace E] (I : Set ℝ) (f : ℝ → Plane → E) :=
  AEStronglyMeasurable (Function.uncurry f) ((volume.restrict I).prod volume)

structure JointData (I : Set ℝ) (Ω : Set Plane) (h : Speed) (v : Flow) (F : Stress) : Prop where
  domain : MeasurableSet Ω
  outside_sub : outside ⊆ Ω
  speed : Measurable h
  velocity : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict I).prod (dx Ω))
  stress : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict I).prod (dx Ω))

variable {I : Set ℝ} {Ω : Set Plane} {ζ ρ : Scalar} {h : Speed} {v : Flow} {F : Stress}
  {ψ : ℝ → Scalar} {μ : Measure ST}

theorem joint_extend {E : Type} [TopologicalSpace E] [Zero E] {f : ℝ → Plane → E}
    (hΩ : MeasurableSet Ω)
    (hf : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict I).prod (dx Ω))) :
    Joint I (fun s => Ω.indicator (f s)) := by
  have he : Function.uncurry (fun s => Ω.indicator (f s)) =
      ((univ : Set ℝ) ×ˢ Ω).indicator (Function.uncurry f) := by
    ext x
    by_cases hx : x.2 ∈ Ω <;> simp [Function.uncurry, hx]
  unfold Joint
  rw [he, aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hΩ),
    ← Measure.prod_restrict, Measure.restrict_univ]
  exact hf

theorem joint_of_support {E : Type} [TopologicalSpace E] [Zero E] {f : ℝ → Plane → E}
    (hΩ : MeasurableSet Ω)
    (hf : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict I).prod (dx Ω)))
    (ho : ∀ s y, y ∉ Ω → f s y = 0) : Joint I f := by
  have he : (fun s => Ω.indicator (f s)) = f := by
    funext s y
    by_cases hy : y ∈ Ω
    · exact indicator_of_mem hy _
    · exact (indicator_of_notMem hy _).trans (ho s y hy).symm
  exact he ▸ joint_extend hΩ hf

theorem joint_of_band {a : ℝ → Scalar} (hΩ : MeasurableSet Ω) (ho : outside ⊆ Ω)
    (ha : ∀ s, tsupport (a s) ⊆ band)
    (hm : AEStronglyMeasurable (Function.uncurry a) ((volume.restrict I).prod (dx Ω))) :
    Joint I a :=
  joint_of_support hΩ hm (fun s _ hy => image_eq_zero_of_notMem_tsupport
    (fun hh => hy (ho (band_subset (ha s hh)).1)))

theorem joint_centered {a : ℝ → Scalar} (ha : Joint I a) (hr : UnitBump ρ) :
    Joint I (fun s => centered (a s) ρ) :=
  ha.sub (ha.integral_prod_right'.comp_fst.mul
    (hr.1.1.continuous.comp continuous_snd).aestronglyMeasurable)

private theorem joint_U (hv : AEStronglyMeasurable (Function.uncurry v) μ) (i : Fin 2) :
    AEStronglyMeasurable (fun x : ST => U (v x.1 x.2) i) μ := by
  have hc : Continuous (fun z : Vec => U z i) := by
    unfold U
    split_ifs <;> fun_prop
  exact hc.comp_aestronglyMeasurable hv

private theorem joint_A (hf : AEStronglyMeasurable (Function.uncurry F) μ) (i j : Fin 2) :
    AEStronglyMeasurable (fun x : ST => A (F x.1 x.2) i j) μ :=
  (joint_U (v := fun s y => F s y j) ((continuous_apply j).comp_aestronglyMeasurable hf) i).neg

private theorem space {g : Scalar} (hg : Continuous g) :
    AEStronglyMeasurable (fun x : ST => g x.2) μ :=
  (hg.comp continuous_snd).aestronglyMeasurable

private theorem joint_curl {g : Scalar} (hv : AEStronglyMeasurable (Function.uncurry v) μ)
    (hg : ContDiff ℝ ∞ g) :
    AEStronglyMeasurable (fun x : ST => curlTerm (v x.1 x.2) g x.2) μ := by
  simp only [curlTerm, Fin.sum_univ_two]
  exact ((joint_U hv 0).mul (space (smooth_Dx hg 0).continuous)).add
    ((joint_U hv 1).mul (space (smooth_Dx hg 1).continuous))

namespace JointData

theorem drift (hd : JointData I Ω h v F) :
    AEStronglyMeasurable (fun x : ST => h x.1) ((volume.restrict I).prod (dx Ω)) :=
  (hd.speed.comp measurable_fst).aestronglyMeasurable

theorem zero (hd : JointData I Ω h v F) (hz : Mask ζ) : Joint I (b₀ ζ h v F) := by
  apply joint_of_band hd.domain hd.outside_sub (hz.support_b₀ h v F)
  have hh := hd.drift
  have hc (i : Fin 2) := (joint_U hd.velocity i).mul
    ((hh.mul (space (smooth_Dx (smooth_Dx hz.smooth 0) i).continuous)).add
      (space (smooth_Dx (smooth_lap hz.smooth) i).continuous))
  have hf (i j : Fin 2) := (joint_A hd.stress i j).mul
    (space (smooth_Dx (smooth_Dx hz.smooth i) j).continuous)
  have he (s : ℝ) (i : Fin 2) : Dx i (Vorticity.comm ζ (h s)) =
      h s • Dx i (Dx 0 ζ) + Dx i (Δs ζ) := by
    have ha : ContDiff ℝ ∞ (h s • Dx 0 ζ) := (smooth_Dx hz.smooth 0).const_smul (h s)
    rw [Vorticity.comm, Dx_add ha (smooth_lap hz.smooth),
      Dx_scale (smooth_Dx hz.smooth 0)]
  unfold Function.uncurry
  simp only [b₀, curlTerm, forceTerm, Fin.sum_univ_two, he]
  exact ((hc 0).add (hc 1)).add (((hf 0 0).add (hf 0 1)).add ((hf 1 0).add (hf 1 1)))

theorem first (hd : JointData I Ω h v F) (hz : Mask ζ) (i : Fin 2) :
    Joint I (b₁ ζ h v F i) := by
  apply joint_of_band hd.domain hd.outside_sub (hz.support_b₁ h v F i)
  have hh := hd.drift
  have hc := (joint_U hd.velocity i).mul
    ((hh.mul (space (smooth_Dx hz.smooth 0).continuous)).add (space (smooth_lap hz.smooth).continuous))
  have hf (j : Fin 2) := ((joint_A hd.stress i j).add (joint_A hd.stress j i)).mul
    (space (smooth_Dx hz.smooth j).continuous)
  unfold Function.uncurry
  simp only [b₁, Fin.sum_univ_two]
  exact ((hc.add (aestronglyMeasurable_const.mul
    (joint_curl hd.velocity (smooth_Dx hz.smooth i)))).add ((hf 0).add (hf 1))).neg

theorem second (hd : JointData I Ω h v F) (hz : Mask ζ) (i j : Fin 2) :
    Joint I (b₂ ζ v i j) := by
  apply joint_of_band hd.domain hd.outside_sub (hz.support_b₂ v i j)
  exact (aestronglyMeasurable_const.mul (joint_U hd.velocity i)).mul
    (space (smooth_Dx hz.smooth j).continuous)

theorem force (hd : JointData I Ω h v F) (hz : Mask ζ) : Joint I (cutForce ζ F) := by
  refine joint_of_support hd.domain ((space hz.smooth.continuous).smul hd.stress) ?_
  intro s y hy
  simp [cutForce, zero_off hz hd.outside_sub hy]

theorem cut (hd : JointData I Ω h v F) (hz : Mask ζ) (hs : Joint I ψ) :
    Joint I (cutVelocity ζ v ψ) := by
  rw [← extend_cutVelocity hz hd.outside_sub]
  exact ((space hz.smooth.continuous).smul (joint_extend hd.domain hd.velocity)).sub
    (hs.smul ((Geometry.smooth_streamVelocity hz.smooth).continuous.comp
      continuous_snd).aestronglyMeasurable)

theorem error (hd : JointData I Ω h v F) (hz : Mask ζ) (hs : Joint I ψ) :
    Joint I (cutError ζ v ψ) := by
  rw [← extend_error hz hd.outside_sub]
  exact (aestronglyMeasurable_const.mul
    (joint_curl (v := extend Ω v) (joint_extend hd.domain hd.velocity) hz.smooth)).add
      (hs.mul (space (smooth_lap hz.smooth).continuous))

end JointData
end Finn.FarSource
