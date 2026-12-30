-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StationaryBoostProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryBoost.Interior

/-! Evaluate translated dilates against continuous data. The fixed profile
coordinates give continuity down to scale zero. Physical coordinates
allow differentiation at positive scales without differentiating data. -/

def sample (A m : Field) (x : Plane) (s : ℝ) : ℝ :=
  ∫ z, inner ℝ (A (x + s • z)) (m z)

def atScale {E : Type} (m : Plane → E) (x : Plane) (s : ℝ) (y : Plane) := m (s⁻¹ • (y-x))

variable {m A : Field} {x : Plane} {s : ℝ}

theorem sample_eq (A m : Field) (x : Plane) (hs : 0 < s) :
    sample A m x s = ∫ y, (s^2)⁻¹ * inner ℝ (A y) (atScale m x s y) := by
  rw [integral_const_mul, ← integral_add_left_eq_self
    (fun y => inner ℝ (A y) (atScale m x s y)) x]
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun z => inner ℝ (A (x + z)) (atScale m x s (x + z))) s (hR := hs.le)
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane, Module.finrank_prod], smul_eq_mul] at h
  simpa only [sample, atScale, add_sub_cancel_left, inv_smul_smul₀ hs.ne'] using h

theorem sample_cont (hA : Continuous A) (hm : SmoothTest unitDisk m) :
    Continuous (fun p : Plane × ℝ => sample A m p.1 p.2) := by
  let f := fun (p : Plane × ℝ) (z : Plane) => inner ℝ (A (p.1 + p.2 • z)) (m z)
  have hc : Continuous f.uncurry :=
    (hA.comp ((continuous_fst.fst).add (continuous_fst.snd.smul continuous_snd))).inner
      (hm.1.continuous.comp continuous_snd)
  have he (p : Plane × ℝ) : sample A m p.1 p.2 = ∫ z in tsupport m, f p z := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [f,image_eq_zero_of_notMem_tsupport hz]
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous hc hm.2.1

private theorem integrate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [LocallyCompactSpace X] {u : Set X} {a : X} (hu : u ∈ 𝓝 a) {S : Set Plane} (hc : IsCompact S)
    {f : X → Plane → ℝ} {D : X → Plane → X →L[ℝ] ℝ}
    (hf : ContinuousOn f.uncurry (u ×ˢ S)) (hD : ContinuousOn D.uncurry (u ×ˢ S))
    (hd : ∀ b ∈ u, ∀ y, HasFDerivAt (fun z => f z y) (D b y) b)
    (hz : ∀ b, ∀ y ∉ S, f b y = 0) :
    ∃ L : X →L[ℝ] ℝ, HasFDerivAt (fun z => ∫ y, f z y) L a ∧ ∀ w, L w = ∫ y, D a y w := by
  have he (b) : (∫ y, f b y) = ∫ y in S, f b y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hz b)).symm
  have hd' (b) (hb : b ∈ u) (y) : fderiv ℝ (fun z => f z y) b = D b y := (hd b hb y).fderiv
  have hi := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space
    (F := f) (𝕜 := ℝ) (μ := volume) hu hc hc.measure_ne_top (Subset.refl _) hf
    (fun y _ b hb => (hd b hb y).differentiableAt.differentiableWithinAt)
    (hD.congr fun p hp => hd' p.1 hp.1 p.2)
  have ha := mem_of_mem_nhds hu
  simp_rw [hd' a ha] at hi
  simp_rw [he]
  refine ⟨_,hi,fun w => ?_⟩
  have hcont : ContinuousOn (D a) S :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨ha,h⟩)
  rw [ContinuousLinearMap.integral_apply (hcont.integrableOn_compact hc)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [← hd' a ha, show (fun z => f z y) = 0 from funext fun z => hz z y hy]
  simp

private def integrand (A m : Field) (x : Plane) (s : ℝ) (y : Plane) :=
  (s^2)⁻¹ * inner ℝ (A y) (atScale m x s y)

private theorem scale_deriv (A : Field) (hm : SmoothTest unitDisk m)
    (x y : Plane) (hs : 0 < s) :
    HasDerivAt (fun t => integrand A m x t y)
      (-s⁻¹ * integrand A (dilation m) x s y) s := by
  let z := s⁻¹ • (y-x)
  have hz : HasDerivAt (fun t : ℝ => t⁻¹ • (y-x)) (-s⁻¹ • z) s := by
    have h := ((hasDerivAt_id' s).inv hs.ne').smul_const (y-x)
    convert h using 1
    simp only [z,smul_smul]
    congr 1
    field_simp
  have hd := (hm.1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt s hz
  have hh := (((hasDerivAt_id' s).pow 2).inv (pow_ne_zero 2 hs.ne')).mul
    ((hasDerivAt_const s (A y)).inner ℝ hd)
  change HasDerivAt (fun t : ℝ => (t^2)⁻¹ * inner ℝ (A y) (m (t⁻¹ • (y-x))))
    (-s⁻¹ * ((s^2)⁻¹ * inner ℝ (A y) (dilation m z))) s
  convert hh using 1
  · rfl
  simp [dilation, z, real_inner_smul_right, inner_add_right]
  field_simp
  ring

theorem sample_scale (hA : Continuous A) (hc : HasCompactSupport A)
    (hm : SmoothTest unitDisk m) (x : Plane) (hs : 0 < s) :
    HasDerivAt (sample A m x) (-s⁻¹ * sample A (dilation m) x s) s := by
  let d := fun t y => -t⁻¹ * integrand A (dilation m) x t y
  let D := fun t y => (ContinuousLinearMap.id ℝ ℝ).smulRight (d t y)
  have h (g : Field) (hg : Continuous g) :
      ContinuousOn (integrand A g x).uncurry (Ioi 0 ×ˢ tsupport A) := by
    have ht : ContinuousOn (fun p : ℝ × Plane => p.1⁻¹) (Ioi 0 ×ˢ tsupport A) :=
      continuous_fst.continuousOn.inv₀ fun p hp => (show (0:ℝ) < p.1 from hp.1).ne'
    exact ((ht.pow 2).mul ((hA.comp continuous_snd).continuousOn.inner
      (hg.comp_continuousOn (ht.smul (continuous_snd.sub
        (continuous_const (y := x))).continuousOn)))).congr
        fun p _ => by simp [Function.uncurry,integrand,atScale]
  have hg : Continuous (dilation m) := (hm.1.continuous.const_smul (2:ℝ)).add
    ((hm.1.continuous_fderiv (by simp)).clm_apply continuous_id)
  have hd : ContinuousOn D.uncurry (Ioi 0 ×ˢ tsupport A) := by
    have ht : ContinuousOn (fun p : ℝ × Plane => p.1⁻¹) (Ioi 0 ×ˢ tsupport A) :=
      continuous_fst.continuousOn.inv₀ fun p hp => (show (0:ℝ) < p.1 from hp.1).ne'
    exact ((StrongDual.smulRightL ℝ ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn
      (ht.neg.mul (h _ hg))
  obtain ⟨L,hL,he⟩ := integrate (Ioi_mem_nhds hs) hc (h _ hm.1.continuous) hd
    (fun b hb y => (scale_deriv A hm x y hb).hasFDerivAt)
    (fun b y hy => by simp [integrand,image_eq_zero_of_notMem_tsupport hy])
  have h₁ := hL.hasDerivAt
  rw [he 1] at h₁
  have h₂ : (∫ y, D s y 1) = -s⁻¹ * sample A (dilation m) x s := by
    rw [sample_eq _ _ _ hs, ← integral_const_mul]
    simp [D,d,integrand]
  rw [h₂] at h₁
  exact h₁.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hs)
    fun t ht => sample_eq _ _ _ ht)

private theorem sample_space (hA : Continuous A) (hc : HasCompactSupport A)
    (hm : SmoothTest unitDisk m) (x : Plane) (hs : 0 < s) :
    ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt (fun u => sample A m u s) L x ∧
      ∀ i, L (axis i) = -s⁻¹ * sample A (Dx i m) x s := by
  let f (u y : Plane) := integrand A m u s y
  let J := s⁻¹ • (-ContinuousLinearMap.id ℝ Plane)
  let D (u y : Plane) := (s^2)⁻¹ • ((innerSL ℝ (A y)).comp
    ((fderiv ℝ m (s⁻¹ • (y-u))).comp J))
  have hf : Continuous f.uncurry := continuous_const.mul ((hA.comp continuous_snd).inner
    (hm.1.continuous.comp ((continuous_snd.sub continuous_fst).const_smul s⁻¹)))
  have hd : Continuous D.uncurry := by
    have hh : Continuous (fun p : Plane × Plane => innerSL ℝ (A p.2)) :=
      (innerSL ℝ).continuous.comp (hA.comp continuous_snd)
    exact (hh.clm_comp (((hm.1.continuous_fderiv (by simp)).comp
      ((continuous_snd.sub continuous_fst).const_smul s⁻¹)).clm_comp
        (continuous_const (y := J)))).const_smul ((s^2)⁻¹)
  have hd' (u y : Plane) : HasFDerivAt (fun z => f z y) (D u y) u := by
    have hz := ((hasFDerivAt_id (𝕜 := ℝ) u).const_sub y).const_smul s⁻¹
    have h := (hm.1.differentiable (by simp) _).hasFDerivAt.comp u hz
    exact ((innerSL ℝ (A y)).hasFDerivAt.comp u h).const_smul ((s^2)⁻¹)
  obtain ⟨L,hL,he⟩ := integrate (a := x) univ_mem hc hf.continuousOn hd.continuousOn
    (fun b _ => hd' b) (fun b y hy => by simp [f,integrand,image_eq_zero_of_notMem_tsupport hy])
  refine ⟨L,hL.congr_of_eventuallyEq (Eventually.of_forall fun u => sample_eq A m u hs),fun i => ?_⟩
  rw [he, sample_eq _ _ _ hs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [D,J,atScale,Dx]
  ring

theorem sample_derivative (hA : Continuous A) (hc : HasCompactSupport A)
    (hm : SmoothTest unitDisk m) (x : Plane) (hs : 0 < s) :
    HasFDerivAt (fun u => sample A m u s)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-s⁻¹ * sample A (Dx 0 m) x s) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-s⁻¹ * sample A (Dx 1 m) x s)) x := by
  obtain ⟨L,hL,he⟩ := sample_space hA hc hm x hs
  convert hL using 1
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z.1 • axis 0 + z.2 • axis 1 := by ext <;> simp [axis]
  conv => rhs; arg 2; rw [hz]
  rw [map_add, map_smul, map_smul, he, he]
  rfl

end Finn.StationaryBoost.Interior
