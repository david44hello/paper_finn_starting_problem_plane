-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SpatialEmbedding

@[expose] public section
noncomputable section
open Set
namespace Finn.SpatialEmbedding

attribute [local instance] fact8

variable {Ω : Set Plane} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Interpolate the uniform and Lipschitz estimates at spatial scale √t,
where u is the distance divided by that scale. -/
private theorem interpolate {a K u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u)
    (hs : a ≤ 2 * K) (hl : a ≤ K * u) : a ≤ 2 * K * u ^ (1/8:ℝ) := by
  rcases le_total u 1 with h | h
  · exact hl.trans (mul_le_mul (by linarith : K ≤ 2 * K)
      (Real.self_le_rpow_of_le_one hu h (by norm_num)) hu (by positivity))
  · exact hs.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h (by norm_num)))

/-- The heat operator maps L⁸ into bounded 1/8-Hölder functions at cost
2 C t^(-3/16). Both estimates use the same input vector. -/
private theorem heat_bounds (H : Heat Ω) {t M : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (f : L Ω) (hM : 2 * H.C * t ^ (-(3/16:ℝ)) * ‖f‖ ≤ M) :
    (∀ x ∈ closure Ω, ‖H.ev t x f‖ ≤ M) ∧
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      dist (H.ev t x f) (H.ev t y f) ≤ M * dist x y ^ (1/8:ℝ) := by
  let K := H.C * t ^ (-(1/8:ℝ)) * ‖f‖
  have ht0 := ht.1
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg H.positive.le
    (Real.rpow_nonneg ht0.le _)) (norm_nonneg _)
  have hcost : 2 * K * t ^ (-(1/16:ℝ)) ≤ M := by
    refine le_trans (le_of_eq ?_) hM
    rw [show (-(3/16:ℝ)) = -(1/8) + -(1/16) by norm_num, Real.rpow_add ht0]
    unfold K
    ring
  constructor
  · intro x hx
    have hscale : 1 ≤ t ^ (-(1/16:ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht.2 (by norm_num)
    exact (H.sup t ht x hx f).trans ((show K ≤ 2 * K by linarith).trans
      ((le_mul_of_one_le_right (by positivity) hscale).trans hcost))
  intro x hx y hy
  have hs : dist (H.ev t x f) (H.ev t y f) ≤ 2 * K := by
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (H.sup t ht x hx f) (H.sup t ht y hy f))
  have hl : dist (H.ev t x f) (H.ev t y f) ≤ K * (t ^ (-(1/2:ℝ)) * dist x y) := by
    refine (H.lip t ht x hx y hy f).trans_eq ?_
    rw [show (-(5/8:ℝ)) = -(1/8) + -(1/2) by norm_num, Real.rpow_add ht0]
    unfold K
    ring
  refine (interpolate hK (by positivity) hs hl).trans ?_
  rw [Real.mul_rpow (by positivity) dist_nonneg, ← Real.rpow_mul ht0.le,
    show (-(1/2) * (1/8) : ℝ) = -(1/16) by norm_num, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcost (by positivity)

/-- At time t = lag (n+1), the double law gives one input vector
embed w - S t (embed w) for the entire increment. Its quarter-power
gain leaves t^(1/16) after the spatial Hölder estimate. -/
theorem increments (A : Input Ω Y) : Increments A := by
  let B := max ‖A.embed‖ A.D
  let C := 2 * A.heat.C * B
  let ρ := (1/2:ℝ) ^ (1/16:ℝ)
  have hH := A.heat.positive
  have hB : 0 < B := A.positive.trans_le (le_max_right _ _)
  have hC : 0 < C := by unfold C; positivity
  have hρ : ρ ∈ Ioo (0:ℝ) 1 :=
    ⟨by unfold ρ; positivity, Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)⟩
  refine ⟨C, hC, ρ, hρ, ?_⟩
  intro w
  have hbase := heat_bounds A.heat (t := lag 0) (M := C * ‖w‖) (by simp [lag]) (A.embed w) (by
    rw [show lag 0 = 1 by simp [lag], Real.one_rpow, mul_one]
    refine (mul_le_mul_of_nonneg_left (A.embed.le_opNorm w) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (norm_nonneg _))
  refine ⟨hbase.1, hbase.2, ?_⟩
  intro n
  let t := lag (n+1)
  have hhalf : t ∈ Ioc (0:ℝ) (1/2) := by
    unfold t lag
    rw [pow_succ]
    exact ⟨by positivity, mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨hhalf.1, hhalf.2.trans (by norm_num)⟩
  have hdouble : lag n = 2 * t := by
    unfold t lag
    rw [pow_succ]
    ring
  have hdecay : t ^ (1/16:ℝ) ≤ ρ ^ n := by
    have he : t ^ (1/16:ℝ) = ρ ^ (n+1) := by
      unfold t lag ρ
      rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
        mul_comm ((n+1:ℕ) : ℝ)]
    rw [he, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hρ.1.le _) hρ.2.le
  let f := A.embed w - A.heat.S t (A.embed w)
  have heq (x : Plane) (hx : x ∈ closure Ω) :
      approx A (n+1) x w - approx A n x w = A.heat.ev t x f := by
    unfold approx f
    rw [hdouble, A.heat.double t hhalf x hx, map_sub]
  have hf : ‖f‖ ≤ A.D * t ^ (1/4:ℝ) * ‖w‖ := by
    unfold f
    rw [norm_sub_rev]
    exact A.step t ht w
  have hcost : 2 * A.heat.C * t ^ (-(3/16:ℝ)) * ‖f‖ ≤ C * ρ ^ n * ‖w‖ := by
    have ht0 := ht.1
    calc
      _ ≤ 2 * A.heat.C * t ^ (-(3/16:ℝ)) * (A.D * t ^ (1/4:ℝ) * ‖w‖) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = 2 * A.heat.C * A.D * (t ^ (-(3/16:ℝ)) * t ^ (1/4:ℝ)) * ‖w‖ := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add ht0, show (-(3/16) + 1/4 : ℝ) = 1/16 by norm_num]
        have hD : 2 * A.heat.C * A.D ≤ C :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hD hdecay (by positivity) hC.le)
          (norm_nonneg _)
  obtain ⟨hs, hl⟩ := heat_bounds A.heat ht f hcost
  dsimp only
  constructor
  · intro x hx
    rw [heq x hx]
    exact hs x hx
  intro x hx y hy
  rw [heq x hx, heq y hy]
  exact hl x hx y hy

end Finn.SpatialEmbedding
