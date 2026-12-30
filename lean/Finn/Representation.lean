-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationForce
public import Finn.RepresentationVector

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open Vorticity FarSource

/-! Lemma 5 from a positive whole-plane representation. All costs below
are independent of the trajectory and observation time. No finiteness of
the annular velocity supremum is assumed. -/

def cost (S : ℝ≥0∞) := 32 * (factor 1 3 * S) + 8 * (8 + areaFactor)

theorem cost_lt {S : ℝ≥0∞} (hs : S < ⊤) : cost S < ⊤ := by
  have hf : factor 1 3 < ⊤ := factor_lt le_rfl (by norm_num) (by norm_num)
  have ha := areaFactor_lt
  unfold cost
  finiteness

/-- The two plus four annular coefficients have respective shift
multipliers 4 and 8. The separated part of the disk forcing is charged
to the same order-three kernel as the four second derivatives. -/
private theorem collect (S A Z R L H N O : ℝ≥0∞) :
    6 * (factor 1 3 * (S * A)) * R +
      2 * (4 * (factor 1 3 * (S * (A+Z))) * L) +
      4 * (8 * (factor 1 3 * (S * A)) * H) +
      8 * (areaFactor * Z * H + (8 + areaFactor) * Z * N + Z * O) ≤
    cost S * (A+Z) * (R + L + H) + cost S * Z * (O + N) := by
  let F := factor 1 3 * S
  have h6 : 6 * F ≤ cost S :=
    (mul_le_mul_left (by norm_num : (6:ℝ≥0∞) ≤ 32) F).trans le_self_add
  have h8 : 8 * F ≤ cost S :=
    (mul_le_mul_left (by norm_num : (8:ℝ≥0∞) ≤ 32) F).trans le_self_add
  have h32 : 32 * F + 8 * areaFactor ≤ cost S :=
    add_le_add le_rfl (mul_le_mul_right le_add_self _)
  have hn : 8 * (8 + areaFactor) ≤ cost S := le_add_self
  have ho : 8 ≤ cost S :=
    (le_mul_of_one_le_right' ((by norm_num : (1:ℝ≥0∞) ≤ 8).trans le_self_add)).trans hn
  calc
    _ = 6 * F * A * R + 8 * F * (A+Z) * L +
        (32 * F * A + 8 * areaFactor * Z) * H +
        (8 * Z * O + 8 * (8 + areaFactor) * Z * N) := by unfold F; ring
    _ ≤ cost S * (A+Z) * R + cost S * (A+Z) * L + cost S * (A+Z) * H +
        (cost S * Z * O + cost S * Z * N) := by
      have hA : A ≤ A+Z := le_self_add
      have hZ : Z ≤ A+Z := le_add_self
      have hH : 32 * F * A + 8 * areaFactor * Z ≤ cost S * (A+Z) := by
        refine le_trans ?_ (mul_le_mul_left h32 (A+Z))
        rw [add_mul]
        exact add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hZ _)
      gcongr
    _ = _ := by ring

variable {K : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
  {ζ ρ : Scalar} {ψ : ℝ → Scalar} {B : Flow} {S C : ℝ≥0∞} {D t : ℝ}

/-- Estimate the absolute convolutions at every far-field point, even
before identifying the velocity they represent. -/
theorem total_bound
    (hs : System P.I ζ ρ P.h P.v P.F ψ B 3 6 S)
    (hK : Body K) (hp : P.Solution K T E) (ht : t ∈ P.I)
    (hd : C * cost S ≤ ENNReal.ofReal D) {y : Plane} (hy' : 2 ≤ radius y) :
    C * total K P (coefficients ζ ρ P.h P.v P.F ψ B) t y ≤
      Far.majorant D (P.annulus t + P.Z K) (P.Z K) y := by
  have hc := hs.past hK hp ht
  obtain ⟨hm₁, hm₂, hmf⟩ := moving hp.2.2.1 ht hs
  have hq := localized_le hy' (hc.velocity t le_rfl).error
  have h₁ :
      (∑ i, history P.h t 2 univ (b₁' ζ ρ P.h P.v P.F ψ B i) y) ≤
        2 * (4 * (factor 1 3 * (S * (P.annulus t + P.Z K))) * Far.annularKernel 0 y) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      annular_history 0 hy' (hm₁ i) (hc.first_delay.mono fun _ h => h i)).trans_eq ?_
    simp
    norm_num
  have h₂ :
      (∑ i, ∑ j, history P.h t 3 univ (b₂' ζ ρ P.v ψ i j) y) ≤
        4 * (8 * (factor 1 3 * (S * P.annulus t)) * Far.annularKernel 1 y) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        annular_history 1 hy' (hm₂ i j) ((ae_restrict_mem measurableSet_Ioi).mono
          fun _ h => hc.second_delay (mem_Ioi.mp h).le i j)).trans_eq ?_
    simp
    norm_num
    ring
  have hF := force_history (exterior K P.a) y hmf hp.2.2.2.2.2.2.2.1 hc.near hc.far
  refine (mul_le_mul_right
    ((add_le_add (add_le_add (add_le_add hq h₁) h₂) hF).trans (collect S _ _ _ _ _ _ _)) C).trans ?_
  rw [Far.majorant, mul_add C, ← mul_assoc C, ← mul_assoc C, ← mul_assoc C, ← mul_assoc C]
  exact add_le_add (mul_le_mul_left (mul_le_mul_left hd _) _)
    (mul_le_mul_left (mul_le_mul_left hd _) _)

theorem total_lt_top (hs : System P.I ζ ρ P.h P.v P.F ψ B 3 6 S)
    (hK : Body K) (hp : P.Solution K T E) (ht : t ∈ P.I)
    (hS : S < ⊤) (ha : P.annulus t < ⊤) {y : Plane} (hy : 2 ≤ radius y) :
    total K P (coefficients ζ ρ P.h P.v P.F ψ B) t y < ⊤ := by
  have hd : 1 * cost S ≤ ENNReal.ofReal (cost S).toReal := by
    rw [one_mul, ENNReal.ofReal_toReal (cost_lt hS).ne]
  have hb := total_bound hs hK hp ht hd hy
  rw [one_mul] at hb
  have hw : 1 ≤ ENNReal.ofReal (wake y) := by
    simpa using ENNReal.ofReal_le_ofReal (Far.one_le_wake hy)
  exact (hb.trans ((le_mul_of_one_le_left' hw).trans
    (Far.weighted_majorant_le _ le_add_self hy))).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ha, hp.2.2.2.2.2.2.2.1⟩))

theorem Formula.bound (hr : Formula K P ζ ρ ψ B C)
    (hs : System P.I ζ ρ P.h P.v P.F ψ B 3 6 S)
    (hK : Body K) (hp : P.Solution K T E) (ht : t ∈ P.I)
    (hd : C * cost S ≤ ENNReal.ofReal D) :
    ∀ᵐ y ∂dx far, ‖P.v t y‖ₑ ≤ Far.majorant D (P.annulus t + P.Z K) (P.Z K) y := by
  have hfar : MeasurableSet far := measurableSet_le measurable_const continuous_radius.measurable
  filter_upwards [hr t ht, ae_restrict_mem hfar] with y hv hy
  exact hv.trans (total_bound hs hK hp ht hd hy)

/-- Uniform five-term majorization, starting with the source system
and a positive representation with the actual transport distance. -/
theorem majorization (hK : Body K) (h : Input K T E) : Far.Majorization K T E := by
  obtain ⟨S,C,hS,hC,h⟩ := h
  refine ⟨(C * cost S).toReal + 1, by positivity, ?_⟩
  intro P hp t ht
  obtain ⟨ζ,ρ,ψ,B,hs,hr⟩ := h P hp
  exact hr.bound hs hK hp ht
    ((ENNReal.ofReal_toReal (ENNReal.mul_lt_top hC (cost_lt hS)).ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)))

theorem estimate (hK : Body K) (h : Input K T E) : FarEstimate K T E :=
  Finn.lemma5 hK (majorization hK h)

end Finn.Representation
