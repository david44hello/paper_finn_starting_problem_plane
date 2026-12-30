-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ExtensionLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Extension

open KernelSpace

/-! ## Isolating the representation input on the negative half-line -/

/-- The free evolution of V(0) at positive time with drift h. -/
def propagated (h : Speed) (u : Field) (t : ℝ) (y : Plane) : Vec :=
  heat u t (y - (ShiftDrift.primitive (ShiftDrift.extendOne h) t, 0))

/-- The past stress extended by zero to nonnegative time. -/
def history (u : Field) : Stress :=
  fun t y => if t < 0 then past u t y else 0

variable {u : Field} {Ω : Set Plane} {T : ℝ} {ζ : Plane → ℝ} {f : Stress}
  {h : Speed} {L : HeatKernel} {A : ℝ}

theorem source_eq_add (Ω : Set Plane) (T : ℝ) (ζ : Plane → ℝ) (f : Stress) (u : Field) :
    source Ω T ζ f u = history u + forward Ω T ζ f := by
  funext t y
  by_cases ht : t < 0
  · simp [source, history, ht, forward, ht.not_gt]
  · simp [source, history, ht]

theorem truncate_source (Ω : Set Plane) (T : ℝ) (ζ : Plane → ℝ) (f : Stress) (u : Field) (n : ℕ) :
    truncate (source Ω T ζ f u) n = truncate (history u) n + forward Ω T ζ f := by
  funext t y
  rw [source_eq_add]
  by_cases ht : -(n : ℝ) < t
  · simp [truncate, ht]
  · have hs : ¬ 0 < t := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simp [truncate, ht, forward, hs]

/-- Additivity of the full-past potential on L² inputs. Lemma 8 supplies
integrability for both stages of each integral, and the measurable
representatives allow the exceptional sets to be taken in spatial order. -/
theorem potential_add {G F : Stress} (hh : Start h) (hA : 0 ≤ A) (hL : ProjectedKernelBound L A)
    (hG : MemLp (Function.uncurry G) 2 volume) (hF : MemLp (Function.uncurry F) 2 volume) :
    ∀ᵐ y : Plane, ∀ᵐ t : ℝ,
      potential h L (G + F) t y = potential h L G t y + potential h L F t y := by
  have hs : MemLp (Function.uncurry (G + F)) 2 volume := hG.add hF
  have hm := measurableSet_eq_fun (measurable_output hh hL.1 hs)
    ((measurable_output hh hL.1 hG).add (measurable_output hh hL.1 hF))
  refine (Measure.ae_ae_comm (p := fun t y =>
    potential h L (G + F) t y = potential h L G t y + potential h L F t y) hm).mp ?_
  obtain ⟨_, _, h₈⟩ := lemma8_eLpNorm A hA
  have hp := h₈ h hh L hL
  filter_upwards [(hp _ hG).1, (hp _ hF).1] with t hg hf
  filter_upwards [hg, hf] with y hi hj
  rw [potential, potential, potential, ← integral_add hi.2 hj.2]
  apply integral_congr_ae
  filter_upwards [hi.1, hj.1] with s hgi hfi
  rw [← integral_add hgi hfi]
  simp only [Pi.add_apply, map_add]

/-- Duhamel's formula on the finite negative interval (−n,0), propagated
to t > 0. This input only involves the initial field and projected kernel. -/
def PastFormula (h : Speed) (L : HeatKernel) (u : Field) (T : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ᵐ y ∂dx far, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    propagated h u t y = remainder h u n t y +
      ∫ s in Ioo (-(n : ℝ)) 0, ∫ z : Plane,
        L (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
          ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0)) (past u s z)

theorem potential_history (h : Speed) (L : HeatKernel) (u : Field) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (y : Plane) :
    potential h L (truncate (history u) n) t y =
      ∫ s in Ioo (-(n : ℝ)) 0, ∫ z : Plane,
        L (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
          ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0)) (past u s z) := by
  let F := fun s => ∫ z : Plane,
    L (t - s) (y - z - (ShiftDrift.primitive (ShiftDrift.extendOne h) t -
      ShiftDrift.primitive (ShiftDrift.extendOne h) s, 0)) (past u s z)
  have hs : Ioo (-(n : ℝ)) t ∩ Iio 0 = Ioo (-(n : ℝ)) 0 := by
    ext s
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht⟩, h.2⟩⟩
  have he : (∫ s in Ioo (-(n : ℝ)) t, (Iio 0).indicator F s) =
      ∫ s in Ioo (-(n : ℝ)) 0, F s := by
    rw [setIntegral_indicator measurableSet_Iio, hs]
  rw [potential_truncate]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs' : s < 0 <;> simp [history, hs', F]

/-- Reinsert the regular force without any new Duhamel assumption. -/
theorem PastFormula.finite (hp : PastFormula h L u T)
    (hh : Start h) (hA : 0 ≤ A) (hL : ProjectedKernelBound L A)
    (hG : MemLp (Function.uncurry (source Ω T ζ f u)) 2 volume)
    (hF : MemLp (Function.uncurry (forward Ω T ζ f)) 2 volume) :
    FiniteFormula h L u (source Ω T ζ f u)
      (fun t y => propagated h u t y + potential h L (forward Ω T ζ f) t y) T := by
  have hhst : MemLp (Function.uncurry (history u)) 2 volume := by
    have he : history u = source Ω T ζ f u - forward Ω T ζ f := by
      rw [source_eq_add, add_sub_cancel_right]
    rw [he]
    exact hG.sub hF
  intro n hn
  have hadd := potential_add hh hA hL (truncate_memLp hhst n) hF
  filter_upwards [hp n hn, ae_restrict_of_ae hadd] with y hy ha
  filter_upwards [hy, ae_restrict_of_ae ha, ae_restrict_mem measurableSet_Ioo] with t ht he hpos
  rw [truncate_source, he, potential_history h L u n hpos.1, ht, add_assoc]

end Finn.Extension
