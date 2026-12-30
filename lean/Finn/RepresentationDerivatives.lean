-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationOseen
public import Finn.AdjointFree

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
namespace Oseen

/-! Verify the stationary first and second derivative formulas also
at the center of the Gaussian, by differentiating the bounded integral
in the squared radial variable. -/

private def profile (k : ℕ) (τ u : ℝ) :=
  ∫ s in Ioc (0:ℝ) (1/(4*τ)), s^k * Real.exp (-(u*s))

private theorem profile_deriv (k : ℕ) (τ u : ℝ) :
    HasDerivAt (profile k τ) (-profile (k+1) τ u) u := by
  let F := fun v s : ℝ => s^k * Real.exp (-(v*s))
  let G := fun v s : ℝ => -(s^(k+1) * Real.exp (-(v*s)))
  let a := 1 / (4*τ)
  have hF (v : ℝ) : Continuous (F v) := by unfold F; fun_prop
  have hG : Continuous (Function.uncurry G) := by unfold Function.uncurry G; fun_prop
  have hd (v s : ℝ) : HasDerivAt (fun x => F x s) (G v s) v := by
    convert (((hasDerivAt_id' v).mul_const s).neg.exp.const_mul (s^k)) using 1
    unfold G
    simp only [Pi.neg_apply]
    ring
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := u-1) (b := u+1)).prod
    (isCompact_Icc (a := 0) (b := a))).exists_bound_of_continuousOn hG.continuousOn
  have hb : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) a), ∀ v ∈ Icc (u-1) (u+1), ‖G v s‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact fun v hv => hB (v,s) ⟨hv, Ioc_subset_Icc_self hs⟩
  have hi : IntegrableOn (F u) (Ioc 0 a) :=
    (hF u).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg : AEStronglyMeasurable (G u) (volume.restrict (Ioc (0:ℝ) a)) :=
    (show Continuous (G u) by unfold G; fun_prop).aestronglyMeasurable
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith : u-1 < u) (by linarith : u < u+1))
    (Eventually.of_forall fun v => (hF v).aestronglyMeasurable) hi hg hb
    (integrableOn_const (C := B)) (ae_of_all _ fun s v _ => hd v s)).2
  unfold G at h
  rw [integral_neg] at h
  exact h

private def turnL : Plane →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap {
    toFun := turn
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [turn, add_comm]
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp [turn] }

private def coordL (i : Fin 2) : Plane →L[ℝ] ℝ :=
  if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem coordL_apply (i : Fin 2) (x : Plane) : coordL i x = coord i x := by
  unfold coordL coord
  split <;> rfl

private def q (x : Plane) := radius x ^ 2

private theorem q_deriv (x : Plane) (i : Fin 2) :
    DifferentiableAt ℝ q x ∧ fderiv ℝ q x (axis i) = 2 * coord i x := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)
  have he : q = (fun y : Plane => y.1 ^ 2) + (fun y => y.2 ^ 2) := by
    ext y
    exact Real.sq_sqrt (by positivity)
  rw [he, h.fderiv]
  refine ⟨h.differentiableAt, ?_⟩
  fin_cases i <;> simp [axis, coord, two_smul] <;> ring

private theorem spatial (k : ℕ) (τ : ℝ) (x : Plane) (i : Fin 2) :
    DifferentiableAt ℝ (profile k τ ∘ q) x ∧
      fderiv ℝ (profile k τ ∘ q) x (axis i) = -2 * moment (k+1) τ (radius x) * coord i x := by
  have h := (profile_deriv k τ (q x)).comp_hasFDerivAt x (q_deriv x i).1.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  change -moment (k+1) τ (radius x) * fderiv ℝ q x (axis i) = _
  rw [(q_deriv x i).2]
  ring

def regularized (τ : ℝ) (x : Plane) : Vec :=
  (2 * Real.pi)⁻¹ • (moment 0 τ (radius x) • turn x)

theorem dx_regularized (τ : ℝ) (i : Fin 2) :
    Dx i (regularized τ) = first i τ := by
  ext x : 1
  have h := ((spatial 0 τ x i).1.hasFDerivAt.smul turnL.hasFDerivAt).const_smul
    ((2 * Real.pi)⁻¹)
  change fderiv ℝ ((2 * Real.pi)⁻¹ • ((profile 0 τ ∘ q) • ⇑turnL)) x (axis i) = _
  rw [h.fderiv]
  change (2 * Real.pi)⁻¹ • (moment 0 τ (radius x) • turn (axis i) +
    (fderiv ℝ (profile 0 τ ∘ q) x (axis i)) • turn x) = _
  rw [(spatial 0 τ x i).2]
  norm_num only [Nat.reduceAdd]
  unfold first
  module

theorem dx_first (τ : ℝ) (i j : Fin 2) :
    Dx j (first i τ) = second i j τ := by
  ext x : 1
  have ha := (spatial 0 τ x j).1.hasFDerivAt.smul_const (turn (axis i))
  have hb := ((((spatial 1 τ x j).1.hasFDerivAt.const_mul 2).mul
    (coordL i).hasFDerivAt).smul turnL.hasFDerivAt)
  have hd := (ha.sub hb).const_smul ((2 * Real.pi)⁻¹)
  have he : first i τ = (2 * Real.pi)⁻¹ •
      ((fun z => (profile 0 τ ∘ q) z • turn (axis i)) -
        (((fun z => 2 * (profile 1 τ ∘ q) z) * ⇑(coordL i)) • ⇑turnL)) := by
    funext z
    change first i τ z = (2 * Real.pi)⁻¹ • (moment 0 τ (radius z) • turn (axis i) -
      (2 * moment 1 τ (radius z) * coordL i z) • turn z)
    rw [coordL_apply, first]
  rw [Dx, he]
  rw [hd.fderiv]
  change (2 * Real.pi)⁻¹ • ((fderiv ℝ (profile 0 τ ∘ q) x (axis j)) • turn (axis i) -
    ((2 * moment 1 τ (radius x) * coordL i x) • turn (axis j) +
    (2 * moment 1 τ (radius x) * coordL i (axis j) +
      coordL i x * (2 * fderiv ℝ (profile 1 τ ∘ q) x (axis j))) • turn x)) = _
  rw [(spatial 0 τ x j).2, (spatial 1 τ x j).2, coordL_apply, coordL_apply]
  norm_num only [Nat.reduceAdd]
  unfold second
  module

private theorem moment_identity {τ : ℝ} (ht : 0 < τ) (r : ℝ) :
    moment 0 τ r - r^2 * moment 1 τ r =
      1 / (4*τ) * Real.exp (-(r^2) / (4*τ)) := by
  let g := fun s : ℝ => s^0 * Real.exp (-(r^2*s)) - r^2 * (s^1 * Real.exp (-(r^2*s)))
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => u * Real.exp (-(r^2*u))) (g s) s := by
    have he : HasDerivAt (fun u : ℝ => -(r^2*u)) (-(r^2)) s := by
      simpa only [mul_one] using! ((hasDerivAt_id' s).const_mul (r^2)).neg
    convert (hasDerivAt_id' s).mul he.exp using 1
    unfold g
    ring
  have hc : Continuous g := by unfold g; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 (1/(4*τ)))
  rw [intervalIntegral.integral_of_le (by positivity)] at hi
  rw [moment, moment, ← integral_const_mul, ← integral_sub (moment_integrable 0 τ r)
    ((moment_integrable 1 τ r).const_mul _)]
  simpa only [g, zero_mul, sub_zero, neg_div, mul_one_div] using hi

theorem div_regularized (τ : ℝ) (x : Plane) : divV (regularized τ) x = 0 := by
  simp [divV, Fin.sum_univ_two, dx_regularized, first, turn, axis, coord]
  ring

/-- Checks the sign and normalization of the two-dimensional inverse
curl against the Gaussian already used by the whole-plane heat flow. -/
theorem curl_regularized {τ : ℝ} (ht : 0 < τ) (x : Plane) :
    Dx 0 (regularized τ) x 1 - Dx 1 (regularized τ) x 0 = Adjoint.heatDensity τ x := by
  rw [dx_regularized, dx_regularized]
  calc
    _ = (moment 0 τ (radius x) - radius x ^ 2 * moment 1 τ (radius x)) / Real.pi := by
      have h : radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
      rw [h]
      simp [first, turn, axis, coord]
      ring
    _ = _ := by
      rw [moment_identity ht, Adjoint.heatDensity]
      ring

end Oseen
end Finn.Representation
