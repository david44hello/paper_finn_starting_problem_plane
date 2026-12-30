-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderDomain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! Joint Hölder continuity on the closed exterior, with time and space
measured by the product metric. The representative is defined using the
fractional-domain path, including at t = 3. -/

variable {K Ω : Set Plane} {T : Evolution} {a s t : ℝ} {E : Field} {v : Flow}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem lift_holder (hE : Lift E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, dist (E x) (E y) ≤ C * dist x y ^ (1/8:ℝ) := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hE.2.1 hE.1 (by simp)
  obtain ⟨B,hB⟩ := hE.2.1.exists_bound_of_continuous hE.1.continuous
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨L + (B+B),by positivity,?_⟩
  intro x y
  rcases le_total (dist x y) 1 with h|h
  · have hp : dist x y ≤ dist x y ^ (1/8:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h
        (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1/8:ℝ) ≤ 1)
    exact (hL.dist_le_mul x y).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
      hp dist_nonneg (by positivity))
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans ((add_le_add (hB _) (hB _)).trans
    ((le_add_of_nonneg_left (NNReal.coe_nonneg L)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h (by norm_num)))))

namespace Fractional

variable (A : Fractional Ω T a X Y) (p : Load Ω T a E) (d : Data Ω E v 8)
  [CompleteSpace X] [SecondCountableTopology X]

def representative (v : Flow) : Flow := fun t => A.view.field (A.j (A.path p v t)) - E

include d in
theorem eighth (ho : IsOpen Ω) (hE : Lift E) (hm : StokesMild Ω T a E v) :
    (∀ t ≥ (3:ℝ), v t =ᵐ[dx Ω] A.representative p v t) ∧
    ∃ C : ℝ≥0, HolderOnWith C (1/8) (Function.uncurry (A.representative p v))
      (Ici 3 ×ˢ closure Ω) := by
  have hc := A.view.nonneg
  have hr := A.radiusX_nonneg p d
  have ht := A.timeConstant_nonneg p d
  obtain ⟨L,hL,he⟩ := lift_holder hE
  let B := A.view.C * (‖A.j‖ * A.radiusX p d)
  let D := A.view.C * A.timeConstant p d
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 ≤ D + B + L := by positivity
  refine ⟨?_,⟨_,hC⟩,holderOn_of_dist hC ?_⟩
  · intro t ht
    have h := (A.path_ae p d ho hm ht).sub (EventuallyEq.rfl (f := E))
    rw [add_sub_cancel_right] at h
    exact h
  rintro ⟨t,x⟩ ⟨ht',hx⟩ ⟨s,y⟩ ⟨hs,hy⟩
  let w (r : ℝ) := A.j (A.path p v r)
  let V (r : ℝ) := A.view.field (w r)
  have htime : dist (V t x) (V s x) ≤ D * dist t s ^ (1/8:ℝ) := by
    change dist (A.view.ev x (w t)) (A.view.ev x (w s)) ≤ _
    rw [dist_eq_norm,← map_sub]
    refine (A.view.bound _ x hx).trans ?_
    rw [← dist_eq_norm,show D = A.view.C * A.timeConstant p d from rfl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.time p d ho hm hs ht') hc
  have hspace : dist (V s x) (V s y) ≤ B * dist x y ^ (1/8:ℝ) := by
    have hb := (A.j.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (A.path_bound p d ho hm hs) (norm_nonneg _))
    exact (A.view.space (w s) _ hx _ hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc) (by positivity))
  have hv := (dist_triangle (V t x) (V s x) (V s y)).trans (add_le_add htime hspace)
  have h₁ := Real.rpow_le_rpow dist_nonneg (le_max_left (dist t s) (dist x y))
    (by norm_num : (0:ℝ) ≤ 1/8)
  have h₂ := Real.rpow_le_rpow dist_nonneg (le_max_right (dist t s) (dist x y))
    (by norm_num : (0:ℝ) ≤ 1/8)
  change dist (V t x - E x) (V s y - E y) ≤ (D + B + L) * dist (t,x) (s,y) ^ (1/8:ℝ)
  rw [Prod.dist_eq,add_mul,add_mul,dist_eq_norm,sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  rw [← dist_eq_norm,← dist_eq_norm]
  exact add_le_add (hv.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hD)
    (mul_le_mul_of_nonneg_left h₂ hB))) ((he x y).trans (mul_le_mul_of_nonneg_left h₂ hL))

include d in
theorem regular (ho : IsOpen Ω) (hE : Lift E) (hm : StokesMild Ω T a E v) :
    Regular Ω v (A.representative p v) := by
  obtain ⟨he,C,hC⟩ := A.eighth p d ho hE hm
  exact ⟨he,C,1/8,by norm_num,hC⟩

end Fractional

/-- The choice of domains and constants may depend on the obstacle scale.
No uniformity in a is needed. -/
def Domains (Ω : Set Plane) (T : Evolution) (a : ℝ) : Prop :=
  ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (_ : CompleteSpace X) (_ : SecondCountableTopology X), Nonempty (Fractional Ω T a X Y)

/-- A version for just the trajectory under consideration. -/
theorem regular_of_stokes {h : Speed} {P : Window.Projection}
    (hK : Body K) (hE : Lift E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hw : Window K T) (hp : Window.Helmholtz K P) (hid : Smoothing.Projected K T P)
    (hm : LateMild K T E) (hh : Start h) (hv : WeakSolution (exterior K a) E h 0 v)
    (hx : flowSize (exterior K a) v < ⊤)
    (hS : StokesMild (exterior K a) T a E v) (hf : Domains (exterior K a) T a) :
    ∃ V, Regular (exterior K a) v V := by
  have ho : IsOpen (exterior K a) :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl
  obtain ⟨_,hi⟩ := uniform_two hK hE ha hw hp hid hm hh hv hx hS
  obtain ⟨_,⟨d⟩⟩ := uniform_q hK hE ha hh hv hx hi (by norm_num : (4:ℝ≥0∞) ≤ 8)
  obtain ⟨p⟩ := load hp hid ha hE
  obtain ⟨X,Y,gx,sx,gy,sy,cx,tx,⟨A⟩⟩ := hf
  exact ⟨_, A.regular p d ho hE hS⟩

end Finn.Holder
