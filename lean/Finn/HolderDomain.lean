-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderFractional

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! A single graph-valued trajectory represents the original velocity plus
lift at each t ≥ 3. Uniqueness in the domain identifies short interval
restarts with the unit interval construction. -/

variable {K Ω : Set Plane} {T : Evolution} {a s t : ℝ} {E : Field} {v : Flow}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Fractional

variable (A : Fractional Ω T a X Y) (p : Load Ω T a E) (d : Data Ω E v 8)
  [CompleteSpace X] [SecondCountableTopology X]

def step (v : Flow) (s t : ℝ) : X :=
  A.S (t-s) (v s + E) + ∫ r in Ioo s t, A.rhs p v t r

def path (v : Flow) (t : ℝ) : X := A.step p v (t-1) t

include d in
/-- The graph integral gives the correct spatial class at this time.
The integral pairing is passed through a continuous linear functional. -/
theorem step_ae (ho : IsOpen Ω) (hm : StokesMild Ω T a E v) (hs : 2 ≤ s)
    (hst : t-s ∈ Ioc 0 1) :
    v t + E =ᵐ[dx Ω] A.view.field (A.j (A.step p v s t)) := by
  have : IsLocallyFiniteMeasure (dx Ω) := by unfold dx; infer_instance
  have ht : 2 ≤ t := hs.trans (sub_pos.mp hst.1).le
  refine ae_of_tests ho ((d.mem ht).locallyIntegrable (by norm_num))
    ((A.view.mem ho _).locallyIntegrable le_top) ?_
  intro g hg
  have he := (hm s (by linarith) t hst g hg).2
  rw [he,pairing_congr g (A.forward s t hst _ (d.mem hs) (d.sol s hs))]
  let L := (A.view.testMap ho g hg).comp A.j
  change L (A.S (t-s) (v s + E)) + _ = L (A.step p v s t)
  rw [step,map_add,← L.integral_comp_comm (A.rhs_integral p d ho hm hs hst).1]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact pairing_congr g (A.rhs_ae p d (hs.trans hr.1.le) (Smoothing.lag hst hr))

include d in
theorem path_ae (ho : IsOpen Ω) (hm : StokesMild Ω T a E v) (ht : 3 ≤ t) :
    v t + E =ᵐ[dx Ω] A.view.field (A.j (A.path p v t)) :=
  A.step_ae p d ho hm (by linarith : 2 ≤ t-1) (by simp)

def radiusX := A.C * d.Z.toReal + 8 * A.mass p d

omit [CompleteSpace X] [SecondCountableTopology X] in
theorem radiusX_nonneg : 0 ≤ A.radiusX p d :=
  add_nonneg (mul_nonneg A.nonneg ENNReal.toReal_nonneg)
    (mul_nonneg (by norm_num) (A.mass_nonneg p d))

theorem path_bound (ho : IsOpen Ω) (hm : StokesMild Ω T a E v) (ht : 3 ≤ t) :
    ‖A.path p v t‖ ≤ A.radiusX p d := by
  have hs : 2 ≤ t-1 := by linarith
  have hst : t-(t-1) ∈ Ioc (0:ℝ) 1 := by simp
  have hf := A.smoothing _ hst _ (d.mem hs) (d.sol _ hs)
  have hi := (A.rhs_integral p d ho hm hs hst).2
  rw [show t-(t-1) = 1 by ring, Real.one_rpow, mul_one] at hf hi
  rw [path,step,show t-(t-1) = 1 by ring]
  exact (norm_add_le _ _).trans (add_le_add (hf.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono d.zfin.ne (d.z _ hs)) A.nonneg)) hi)

include d in
theorem restart (ho : IsOpen Ω) (hm : StokesMild Ω T a E v)
    (hs : 3 ≤ s) (hst : t-s ∈ Ioc 0 1) :
    A.path p v t = A.step p v s t := by
  have ht := hs.trans (sub_pos.mp hst.1).le
  apply A.inj
  exact A.view.inj _ _ ((A.path_ae p d ho hm ht).symm.trans
    (A.step_ae p d ho hm (by linarith) hst))

def shortConstant := A.C * A.radiusX p d + ‖A.j‖ * (8 * A.mass p d)

/-- Short times. The old data contribute the fractional semigroup
increment. The new source contributes the integrated 7/8 singularity. -/
theorem short_time (ho : IsOpen Ω) (hm : StokesMild Ω T a E v)
    (hs : 3 ≤ s) (hst : t-s ∈ Ioc 0 1) :
    ‖A.j (A.path p v t) - A.j (A.path p v s)‖ ≤
      A.shortConstant p d * (t-s)^(1/8:ℝ) := by
  have he := A.increment _ hst _ _ (A.path_ae p d ho hm hs)
  have hb := he.trans (mul_le_mul_of_nonneg_left (A.path_bound p d ho hm hs)
    (mul_nonneg A.nonneg (Real.rpow_nonneg hst.1.le _)))
  have hi := (A.rhs_integral p d ho hm (show 2 ≤ s by linarith) hst).2
  have hj := (A.j.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  rw [A.restart p d ho hm hs hst,step,map_add,add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hb hj).trans_eq ?_)
  unfold shortConstant
  ring

def timeConstant := A.shortConstant p d + 2 * (‖A.j‖ * A.radiusX p d)

omit [CompleteSpace X] [SecondCountableTopology X] in
theorem timeConstant_nonneg : 0 ≤ A.timeConstant p d := by
  have := A.mass_nonneg p d
  have := A.radiusX_nonneg p d
  have := A.nonneg
  unfold timeConstant shortConstant
  positivity

private theorem ordered_time (ho : IsOpen Ω) (hm : StokesMild Ω T a E v)
    (hs : 3 ≤ s) (hst : s ≤ t) :
    ‖A.j (A.path p v t) - A.j (A.path p v s)‖ ≤
      A.timeConstant p d * (t-s)^(1/8:ℝ) := by
  have hr := A.radiusX_nonneg p d
  have hp := A.mass_nonneg p d
  have hc := A.nonneg
  have hτ := sub_nonneg.mpr hst
  rcases hst.eq_or_lt with rfl|hlt
  · simp
  rcases le_total (t-s) 1 with h|h
  · exact (A.short_time p d ho hm hs ⟨sub_pos.mpr hlt,h⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hb (r : ℝ) (hr : 3 ≤ r) : ‖A.j (A.path p v r)‖ ≤ ‖A.j‖ * A.radiusX p d :=
    (A.j.le_opNorm _).trans (mul_le_mul_of_nonneg_left (A.path_bound p d ho hm hr) (norm_nonneg _))
  refine (norm_sub_le _ _).trans ((add_le_add (hb t (hs.trans hst)) (hb s hs)).trans ?_)
  rw [← two_mul]
  exact (le_add_of_nonneg_left (show 0 ≤ A.shortConstant p d by unfold shortConstant; positivity)).trans
    (le_mul_of_one_le_right (A.timeConstant_nonneg p d) (Real.one_le_rpow h (by norm_num)))

/-- Uniform Hölder continuity in the lower fractional domain for all
late times, including arbitrary gaps. -/
theorem time (ho : IsOpen Ω) (hm : StokesMild Ω T a E v) (hs : 3 ≤ s) (ht : 3 ≤ t) :
    dist (A.j (A.path p v t)) (A.j (A.path p v s)) ≤
      A.timeConstant p d * dist t s ^ (1/8:ℝ) := by
  rw [dist_eq_norm,Real.dist_eq]
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact A.ordered_time p d ho hm hs h
  rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact A.ordered_time p d ho hm ht h

end Fractional
end Finn.Holder
