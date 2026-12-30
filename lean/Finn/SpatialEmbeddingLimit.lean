-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SpatialEmbedding

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialEmbedding

open Holder
variable {Ω : Set Plane} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : Input Ω Y} {x : Plane}

local instance eight : Fact (1 ≤ (8:ℝ≥0∞)) := ⟨by norm_num⟩

/-- The velocity evaluated at a point of the closed exterior is
the limit of the dyadic approximations. -/
def value (A : Input Ω Y) (x : Plane) (w : Y) : Vec :=
  limUnder atTop (fun n => approx A n x w)

theorem converges (h : Increments A) (hx : x ∈ closure Ω) (w : Y) :
    Tendsto (fun n => approx A n x w) atTop (𝓝 (value A x w)) := by
  obtain ⟨C,_,ρ,hρ,hc⟩ := h
  refine (cauchySeq_of_le_geometric ρ (C * ‖w‖) hρ.2 ?_).tendsto_limUnder
  intro n
  rw [dist_comm,dist_eq_norm,mul_right_comm C]
  exact ((hc w).2.2 n).1 x hx

theorem spatial (h : Increments A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w,
      (∀ x ∈ closure Ω, ‖value A x w‖ ≤ B * ‖w‖) ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        dist (value A x w) (value A y w) ≤ B * ‖w‖ * dist x y ^ (1/8:ℝ) := by
  have ht {x : Plane} := converges (x := x) h
  obtain ⟨C,hC,ρ,hρ,hc⟩ := h
  have := sub_pos.mpr hρ.2
  refine ⟨C/(1-ρ)+C,by positivity,?_⟩
  intro w
  have hb {z : ℕ → Vec} {v : Vec} {D : ℝ} (h₀ : ‖z 0‖ ≤ C * ‖w‖ * D)
      (hd : ∀ n, ‖z (n+1) - z n‖ ≤ C * ρ^n * ‖w‖ * D)
      (hz : Tendsto z atTop (𝓝 v)) :
      ‖v‖ ≤ (C/(1-ρ)+C) * ‖w‖ * D := by
    have hstep (n : ℕ) : dist (z n) (z (n+1)) ≤ C * ‖w‖ * D * ρ^n := by
      rw [dist_comm,dist_eq_norm]
      exact (hd n).trans_eq (by ring)
    have hdist := dist_le_of_le_geometric_of_tendsto₀ ρ _ hρ.2 hstep hz
    have hi := dist_triangle v (z 0) 0
    rw [dist_zero_right,dist_zero_right,dist_comm v] at hi
    exact hi.trans ((add_le_add hdist h₀).trans_eq (by ring))
  constructor
  · intro x hx
    simpa only [mul_one] using hb (D := 1)
      (by rw [mul_one]; exact (hc w).1 x hx)
      (fun n => by rw [mul_one]; exact ((hc w).2.2 n).1 x hx) (ht hx w)
  · intro x hx y hy
    rw [dist_eq_norm]
    refine hb ?_ ?_ ((ht hx w).sub (ht hy w))
    · simpa only [dist_eq_norm] using (hc w).2.1 x hx y hy
    · intro n
      rw [sub_sub_sub_comm]
      simpa only [dist_eq_norm] using ((hc w).2.2 n).2 x hx y hy

theorem evaluated (h : Increments A) (x : Plane) :
    ∃ L : Y →L[ℝ] Vec, x ∈ closure Ω → ∀ w, L w = value A x w := by
  by_cases hx : x ∈ closure Ω
  · let R : Y →ₗ[ℝ] Vec := {
      toFun := value A x
      map_add' := fun u v =>
        tendsto_nhds_unique (converges h hx (u+v))
          (((converges h hx u).add (converges h hx v)).congr
            fun _ => by simp [approx])
      map_smul' := fun c u =>
        tendsto_nhds_unique (converges h hx (c • u))
          ((tendsto_const_nhds.smul (converges h hx u)).congr
            fun _ => by simp [approx]) }
    obtain ⟨B,_,hb⟩ := spatial h
    exact ⟨R.mkContinuous B (fun w => (hb w).1 x hx), fun _ _ => rfl⟩
  · exact ⟨0,fun hm => (hx hm).elim⟩

theorem embed_limit (A : Input Ω Y) (w : Y) :
    Tendsto (fun n => A.heat.S (lag n) (A.embed w)) atTop (𝓝 (A.embed w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto lag atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr := (hl.rpow_const (p := 1/4) (Or.inr (by norm_num))).const_mul A.D
  have hz := hr.mul_const ‖w‖
  rw [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,zero_mul] at hz
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => A.step _ ?_ w) hz
  exact ⟨by unfold lag; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem represents (ho : IsOpen Ω) (h : Increments A) (w : Y) :
    (fun x => value A x w) =ᵐ[dx Ω] A.embed w := by
  obtain ⟨φ,hφ,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp (embed_limit A w)).exists_seq_tendsto_ae
  have hm (n : ℕ) := A.heat.realizes (lag (φ n))
    ⟨by unfold lag; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩ (A.embed w)
  filter_upwards [ae_restrict_mem ho.measurableSet,hlim,ae_all_iff.mpr hm] with x hx h₁ h₂
  exact tendsto_nhds_unique ((converges h (subset_closure hx) w).comp hφ.tendsto_atTop)
    (h₁.congr fun n => (h₂ n).symm)

end Finn.SpatialEmbedding
