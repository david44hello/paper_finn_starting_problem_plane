-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SpatialEmbeddingView

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SpatialEmbedding


attribute [local instance] fact8
variable {Ω : Set Plane}

/-! Intermediate spaces for the argument of §5. The second component
stores the rescaled differences as a continuous function on the closed
unit interval. Vanishing at zero gives separability with the sup norm. -/

abbrev I := Set.Icc (0:ℝ) 1

def graph (H : Heat Ω) (α : ℝ) : Submodule ℝ (L Ω × C(I,L Ω)) where
  carrier := {p | ∀ t : I, p.2 t = (t:ℝ)^(-α) • (H.S t p.1 - p.1)}
  zero_mem' := by intro t; simp
  add_mem' := by
    intro p q hp hq t
    simp only [Prod.snd_add, add_apply, hp t, hq t, Prod.fst_add, map_add,
      add_sub_add_comm, smul_add]
  smul_mem' := by
    intro r p hp t
    simp only [Prod.smul_snd, smul_apply, hp t, Prod.smul_fst, map_smul,
      ← smul_sub, smul_comm r]

variable {H : Heat Ω} {α : ℝ}

theorem closed (H : Heat Ω) (α : ℝ) :
    IsClosed (graph H α : Set (L Ω × C(I,L Ω))) := by
  change IsClosed {p : L Ω × C(I,L Ω) | ∀ t : I, p.2 t = (t:ℝ)^(-α) • (H.S t p.1 - p.1)}
  rw [ofPred_forall]
  refine isClosed_iInter fun t => isClosed_eq ?_ ?_
  · exact (continuous_snd.eval continuous_const)
  · fun_prop

instance complete (H : Heat Ω) (α : ℝ) : CompleteSpace (graph H α) :=
  (closed H α).completeSpace_coe

def base (H : Heat Ω) (α : ℝ) : (graph H α) →L[ℝ] L Ω :=
  (ContinuousLinearMap.fst ℝ (L Ω) C(I,L Ω)).comp (graph H α).subtypeL

theorem base_inj : Function.Injective (base H α) := by
  intro p q h
  change p.val.1 = q.val.1 at h
  apply Subtype.ext
  refine Prod.ext h ?_
  ext1 t
  exact (p.property t).trans ((congrArg (fun v => (t:ℝ)^(-α) • (H.S t v - v)) h).trans
    (q.property t).symm)

theorem base_le (w : graph H α) : ‖base H α w‖ ≤ ‖w‖ := norm_fst_le w.val

theorem diff_le (w : graph H α) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖H.S t (base H α w) - base H α w‖ ≤ t ^ α * ‖w‖ := by
  let s : I := ⟨t,ht.1.le,ht.2⟩
  have h : ‖w.val.2 s‖ ≤ ‖w‖ := (w.val.2.norm_coe_le_norm s).trans (norm_snd_le w.val)
  rw [w.property s,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.1.le _))
  change _ = t ^ α * (t ^ (-α) * ‖H.S t (base H α w) - base H α w‖)
  rw [← mul_assoc, ← Real.rpow_add ht.1,add_neg_cancel,Real.rpow_zero,one_mul]

theorem graph_bound (w : graph H α) {B : ℝ} (hα : 0 < α)
    (hb : ‖base H α w‖ ≤ B)
    (hd : ∀ t ∈ Ioc (0:ℝ) 1, ‖H.S t (base H α w) - base H α w‖ ≤ t ^ α * B) :
    ‖w‖ ≤ B := by
  change max ‖w.val.1‖ ‖w.val.2‖ ≤ B
  have hB := (norm_nonneg _).trans hb
  refine max_le hb ((ContinuousMap.norm_le _ hB).mpr ?_)
  rintro ⟨t,ht⟩
  rw [w.property, norm_smul]
  change ‖t ^ (-α)‖ * ‖H.S t (base H α w) - base H α w‖ ≤ B
  rcases ht.1.eq_or_lt with e|h
  · rw [← e,Real.zero_rpow (neg_ne_zero.mpr hα.ne'),norm_zero,zero_mul]
    exact hB
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h.le _)]
  refine (mul_le_mul_of_nonneg_left (hd _ ⟨h,ht.2⟩) (Real.rpow_nonneg h.le _)).trans ?_
  rw [← mul_assoc, ← Real.rpow_add h, neg_add_cancel,Real.rpow_zero,one_mul]

end Finn.SpatialEmbedding
