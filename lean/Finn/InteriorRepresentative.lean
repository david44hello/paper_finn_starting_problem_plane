-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.InteriorLift
public import Finn.VolterraRestart
public import Finn.VolterraTest
public import Finn.VolterraLowCompare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.InteriorLift

open VolterraSpace Window
variable {K Ω : Set Plane} {T : Evolution} {P : Projection} {a t s : ℝ} {d : Speed}
  {f : Field} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

local instance factTwoRep : Fact (1 ≤ ENNReal.ofReal 2) := exponent_fact one_lt_two

/-- Local regularity is phrased solely for a representative of an
Lᵖ class. This permits selection after comparing different exponents. -/
def Regular (Ω : Set Plane) (v : Field) : Prop :=
  ∃ u : Field, u =ᵐ[dx Ω] v ∧ ContDiffOn ℝ 1 u Ω

theorem Regular.congr {u v : Field} (h : Regular Ω u) (he : u =ᵐ[dx Ω] v) : Regular Ω v := by
  obtain ⟨w,hw,hc⟩ := h
  exact ⟨w,hw.trans he,hc⟩

variable (D : Inputs K T P a 2) {w : ℝ → X (exterior K a) 2}

theorem half_bound (ht : 0 < t) (hw : D.Solves d f w) :
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ Ioc 0 t, ‖w u‖ ≤ M * u ^ (-(1/2:ℝ)) := by
  obtain ⟨M,hM,h⟩ := hw.bound t ht
  refine ⟨M,hM,fun u hu => ?_⟩
  rw [Real.rpow_neg hu.1.le, ← div_eq_mul_inv,
    le_div_iff₀' (Real.rpow_pos_of_pos hu.1 _)]
  exact h u hu

theorem regular_two (S : Smoothing K T P a Y)
    (hr : VolterraRestart.Laws K T P a 2) (hd : Drift d)
    (hf : Good (exterior K a) 2 f) (hw : D.Solves d f w) (ht : 0 < t)
    (h₄ : ∃ B : ℝ, 0 < B ∧ ∀ u ∈ Ioc 0 t,
      MemLp (w u) 4 (dx (exterior K a)) ∧
      (eLpNorm (w u) 4 (dx (exterior K a))).toReal ≤ B * u ^ (-(3/4:ℝ))) :
    Regular (exterior K a) (D.reconstruct d f w false 0 t) := by
  have hi := integrable S ht hd hw.meas (half_bound D ht hw) h₄
  let z := S.action t (hf.1.toLp f) + ∫ u in Ioo 0 t, d u • S.action (t-u) (w u)
  have he : S.embed z = D.reconstruct d f w false 0 t := by
    unfold z
    rw [map_add, S.agrees t ht,
      ← S.embed.integral_comp_comm hi]
    refine congrArg₂ (· + ·) (VolterraRestart.op_on_good D hr ht hf hf.1.coeFn_toLp false 0) ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [map_smul, S.agrees _ (sub_pos.mpr hu.2)]
    rfl
  rw [← he]
  exact S.regular z

/-- A restart with the same data at exponent 2 is valid at positive
lag. Transfer regularity back to the original exponent by agreement. -/
theorem regular_low {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (E : Inputs K T P a q)
    (hl : VolterraBridge.LowStokes K T P) (hR : VolterraRestart.Laws K T P a q)
    (hr : ∀ d, Drift d → ∀ f, Good (exterior K a) 2 f → ∀ t > 0,
      Regular (exterior K a) (D.reconstruct d f (D.solution d f) false 0 t))
    (hd : Drift d) (hf : Good (exterior K a) q f) (ht : 0 < t) :
    Regular (exterior K a) (E.reconstruct d f (E.solution d f) false 0 t) := by
  let u := t/2
  have hu : 0 < u := half_pos ht
  let g : Field := E.reconstruct d f (E.solution d f) false 0 u
  have hY := (E.solution_spec hd hf).1
  have hg : Good (exterior K a) q g := VolterraRestart.reconstruct_good E hR hd hf hY hu
  have hg' : Good (exterior K a) 2 g :=
    ⟨E.reconstruct_mem_r hd hf hY E.upper le_rfl false 0 hu,hg.2⟩
  have he := VolterraRestart.restart_of_ae E hR hd hf hY hu
    (g := g) EventuallyEq.rfl hu false 0
  rw [show u+u = t by unfold u; ring] at he
  rw [← he]
  have hx := VolterraRestart.drift_shift hd u
  exact (hr _ hx _ hg' u hu).congr (VolterraBridge.low_agree D E hl hx hg' hg hu false 0)

end Finn.InteriorLift
