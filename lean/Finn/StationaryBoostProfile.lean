-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StationaryBoostLinear

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Finn.StationaryBoost.Interior

open Vorticity Finn.Geometry

/-! A compactly supported kernel for integration in the scale parameter.
For a radial primitive B write W = ΔB and ∇W = x k. Then the infinitesimal
dilation of k is ΔW. Each coordinate of this dilation splits into a
Laplacian of a solenoidal test and a gradient. -/

def unitDisk := Metric.closedBall (0 : Plane) 1

def dilation (m : Field) (z : Plane) : Vec := (2 : ℝ) • m z + fderiv ℝ m z z

structure Profile (i : Fin 2) where
  m : Field
  v : Field
  p : Scalar
  mass : ℝ
  pos : 0 < mass
  test : SmoothTest unitDisk m
  sol : SmoothTest unitDisk v
  pot : SmoothTest unitDisk p
  div : ∀ z, divV v z = 0
  integral : ∀ w : Vec, (∫ z, inner ℝ w (m z)) = mass * w i
  identity : ∀ z, ∀ w : Vec, inner ℝ w (dilation m z) =
    inner ℝ w (lap v z) + ∑ j, w j * Dx j p z

private def Q (z : Plane) := z.1 ^ 2 + z.2 ^ 2
private def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ s in (1:ℝ)..t, f s
private def bump : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
private def A := primitive bump
private def B := primitive A
private def radial (f : ℝ → ℝ) (z : Plane) := f (Q z)

private theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 1 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem prim_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  rw [contDiff_infty_iff_deriv, show deriv (primitive f) = f from
    funext fun t => (prim_deriv hf.continuous t).deriv]
  exact ⟨fun t => (prim_deriv hf.continuous t).differentiableAt, hf⟩

private theorem prim_zero {f : ℝ → ℝ} (hf : ∀ t ≥ 1, f t = 0) (t : ℝ) (ht : 1 ≤ t) :
    primitive f t = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards with u hu
  rw [uIoc_of_le ht] at hu
  exact hf u hu.1.le

private theorem bump_zero (t : ℝ) (ht : 1 ≤ t) : bump t = 0 :=
  bump.zero_of_le_dist (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact ht)

private theorem radial_test {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hz : ∀ t ≥ 1, f t = 0) :
    SmoothTest unitDisk (radial f) := by
  have hs : tsupport (radial f) ⊆ unitDisk := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro z h
    rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
    apply (Dirichlet.norm_le_radius z).trans
    exact Real.sqrt_le_one.mpr (le_of_not_ge fun he => h (hz (Q z) he))
  exact ⟨hf.comp (show ContDiff ℝ ∞ Q by unfold Q; fun_prop),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

private theorem smooth_A : ContDiff ℝ ∞ A := prim_smooth bump.contDiff
private theorem test_B : SmoothTest unitDisk (radial B) :=
  radial_test (prim_smooth smooth_A) (prim_zero (prim_zero bump_zero))
private theorem test_bump : SmoothTest unitDisk (radial bump) :=
  radial_test bump.contDiff bump_zero

private def X (i : Fin 2) (z : Plane) := if i = 0 then z.1 else z.2

private theorem smooth_X (i : Fin 2) : ContDiff ℝ ∞ (X i) := by
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

private theorem DX (i : Fin 2) (z : Plane) : Dx i (X i) z = 1 := by
  unfold X
  fin_cases i <;> simp [Dx, axis, fderiv_fst, fderiv_snd]

private theorem DQ (i : Fin 2) (z : Plane) : Dx i Q z = 2 * X i z := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2)).fderiv
  change fderiv ℝ ((fun x : Plane => x.1 ^ 2) + fun x => x.2 ^ 2) z (axis i) = _
  rw [h]
  fin_cases i <;> simp [axis,X]

private theorem radial_deriv {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (i : Fin 2) (z : Plane) : Dx i (radial f) z = (2 * X i z) * radial g z := by
  have hq : ContDiff ℝ ∞ Q := by unfold Q; fun_prop
  have h := ((hf (Q z)).comp_hasFDerivAt z
    (hq.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ Q) z (axis i) = _
  rw [h, ← DQ, mul_comm]
  rfl

private def W := Δs (radial B)
private def Z (i : Fin 2) := X i * radial bump
private def K : Scalar := fun z => 8 * radial bump z + 4 * (Dx 0 (Z 0) z + Dx 1 (Z 1) z)

private theorem W_eq : W = fun z => 4 * (radial A z + Q z * radial bump z) := by
  have hA := (radial_test smooth_A (prim_zero bump_zero)).1
  have he (i) : Dx i (radial B) = (fun _ => (2:ℝ)) * X i * radial A :=
    funext fun z => radial_deriv (prim_deriv smooth_A.continuous) i z
  have hd (i) (z) : Dx i (Dx i (radial B)) z =
      2 * radial A z + 4 * X i z ^ 2 * radial bump z := by
    rw [he, Dx_mul (g := (fun _ => (2:ℝ)) * X i) (contDiff_const.mul (smooth_X i)) hA,
      Dx_mul contDiff_const (smooth_X i)]
    simp only [Pi.add_apply, Pi.mul_apply, DX,
      radial_deriv (f := A) (prim_deriv bump.continuous)]
    simp [Dx]
    ring
  funext z
  simp only [W, Δs, Pi.add_apply, hd]
  simp [X,Q]
  ring

private theorem test_Z (i) : SmoothTest unitDisk (Z i) :=
  ⟨(smooth_X i).mul test_bump.1, test_bump.2.1.mul_left,
    tsupport_mul_subset_right.trans test_bump.2.2⟩

private theorem test_add {u v : Scalar} (hu : SmoothTest unitDisk u) (hv : SmoothTest unitDisk v) :
    SmoothTest unitDisk (u + v) :=
  ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, (tsupport_add _ _).trans (union_subset hu.2.2 hv.2.2)⟩

private theorem test_scale {u : Scalar} (hu : SmoothTest unitDisk u) (c : ℝ) :
    SmoothTest unitDisk ((fun _ => c) * u) :=
  ⟨contDiff_const.mul hu.1, hu.2.1.mul_left, tsupport_mul_subset_right.trans hu.2.2⟩

private theorem test_W : SmoothTest unitDisk W :=
  test_add (testDx (testDx test_B 0) 0) (testDx (testDx test_B 1) 1)

private theorem test_K : SmoothTest unitDisk K :=
  test_add (test_scale test_bump 8) (test_scale
    (test_add (testDx (test_Z 0) 0) (testDx (test_Z 1) 1)) 4)

private theorem mass_K : 0 < ∫ z, K z := by
  have hi {u : Scalar} (hu : SmoothTest unitDisk u) : Integrable u :=
    hu.1.continuous.integrable_of_hasCompactSupport hu.2.1
  have hz (i) : (∫ z, Dx i (Z i) z) = 0 := by
    have h := test_Z i
    simpa [Dx] using Dirichlet.parts_mul (contDiff_const (c := (1:ℝ)))
      (g := Z i) ⟨h.1,h.2.1,subset_univ _⟩ i
  have hp : 0 < ∫ z, radial bump z :=
    test_bump.1.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero test_bump.2.1
      (fun _ => bump.nonneg) (x := 0) (by
        have h := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
        simp [radial,Q,h])
  have h₀ := hi (testDx (test_Z 0) 0)
  have h₁ := hi (testDx (test_Z 1) 1)
  unfold K
  rw [integral_add ((hi test_bump).const_mul 8) ((h₀.fun_add h₁).const_mul 4),
    integral_const_mul, integral_const_mul, integral_add h₀ h₁, hz, hz]
  linarith

private theorem DW (i) : Dx i W = X i * K := by
  have hA := (radial_test smooth_A (prim_zero bump_zero)).1
  have hQ : ContDiff ℝ ∞ Q := by unfold Q; fun_prop
  have hW : W = (fun _ => (4:ℝ)) * (radial A + Q * radial bump) := W_eq
  have hq : ContDiff ℝ ∞ (Q * radial bump) := hQ.mul test_bump.1
  rw [hW, Dx_mul (k := radial A + Q * radial bump) contDiff_const (hA.add hq),
    Dx_add hA hq, Dx_mul hQ test_bump.1]
  funext z
  simp only [Pi.add_apply, Pi.mul_apply, radial_deriv (f := A) (prim_deriv bump.continuous),
    DQ, K, Z, Dx_mul (smooth_X _) test_bump.1, DX,
    radial_deriv (f := ⇑bump) (g := deriv bump) (fun t =>
      (bump.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) t).hasDerivAt)]
  fin_cases i <;> simp [Dx, X, Q] <;> ring

private theorem lap_W (z) : Δs W z = 2 * K z + fderiv ℝ K z z := by
  have hz : z = X 0 z • axis 0 + X 1 z • axis 1 := by ext <;> simp [X,axis]
  conv => rhs; rhs; arg 2; rw [hz]
  simp only [Δs, Pi.add_apply, DW, Dx_mul (smooth_X _) test_K.1,
    Pi.mul_apply, DX, map_add, map_smul, smul_eq_mul]
  unfold Dx
  ring

private def V (j : Fin 2) := streamVelocity (Dx j (radial B))

private theorem test_V (j) : SmoothTest unitDisk (V j) :=
  smoothTest_streamVelocity (testDx test_B j)

private theorem div_V (j) : ∀ z, divV (V j) z = 0 :=
  divV_streamVelocity (testDx test_B j).1

private theorem lap_V (j z) : lap (V j) z = !₂[Dx 1 (Dx j W) z, -Dx 0 (Dx j W) z] := by
  rw [V, lap_rot (testDx test_B j).1, ← Dx_lap (testDx test_B j).1,
    ← Dx_lap (testDx test_B j).1, ← Dx_lap test_B.1]
  rfl

private def m (e : Vec) : Field := fun z => K z • e

private theorem test_m (e) : SmoothTest unitDisk (m e) := by
  have hs : tsupport (m e) ⊆ tsupport K := tsupport_smul_subset_left K (fun _ => e)
  exact ⟨test_K.1.smul contDiff_const, test_K.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans test_K.2.2⟩

private theorem dil_m (e : Vec) (z) : dilation (m e) z = Δs W z • e := by
  unfold dilation m
  rw [fderiv_smul_const (test_K.1.differentiable (by simp) z), lap_W,
    add_smul, smul_smul]
  rfl

private theorem neg_Dx (i : Fin 2) (g : Field) : Dx i (-g) = -Dx i g :=
  funext fun z => by simp [Dx]

private theorem profile₀ : Nonempty (Profile 0) := by
  refine ⟨⟨m e₁,V 1,Dx 0 W,_,mass_K,test_m _,test_V 1,testDx test_W 0,div_V 1,?_,?_⟩⟩
  · intro w
    simp [m, integral_mul_const, e₁, PiLp.inner_apply,
      RCLike.inner_apply, Fin.sum_univ_two]
  · intro z w
    rw [dil_m, lap_V]
    simp [e₁, PiLp.inner_apply, RCLike.inner_apply,
      Fin.sum_univ_two, Δs, Dx_comm test_W.1 1 0]
    ring

private theorem profile₁ : Nonempty (Profile 1) := by
  have ht : SmoothTest unitDisk (-V 0) :=
    ⟨(test_V 0).1.neg, (test_V 0).2.1.neg, by simpa using (test_V 0).2.2⟩
  refine ⟨⟨m !₂[0,1],-V 0,Dx 1 W,_,mass_K,test_m _,ht,testDx test_W 1,?_,?_,?_⟩⟩
  · intro z
    simpa [divV, neg_Dx] using congrArg Neg.neg (div_V 0 z)
  · intro w
    simp [m, integral_mul_const, PiLp.inner_apply,
      RCLike.inner_apply, Fin.sum_univ_two]
  · intro z w
    have hl : lap (-V 0) z = -lap (V 0) z := by
      simp only [lap, neg_Dx, Pi.neg_apply, Finset.sum_neg_distrib]
    rw [dil_m, hl, lap_V]
    simp [PiLp.inner_apply, RCLike.inner_apply,
      Fin.sum_univ_two, Δs, Dx_comm test_W.1 1 0]
    ring

theorem profile (i : Fin 2) : Nonempty (Profile i) := by
  fin_cases i
  · exact profile₀
  · exact profile₁

end Finn.StationaryBoost.Interior
