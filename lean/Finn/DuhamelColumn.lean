-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraTopSolve
public import Finn.VolterraSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.DuhamelColumn

open Window VolterraTop

variable {K : Set Plane} {T : Evolution} {P : Projection}
  {q a t s : ℝ} {d : Speed} {F : Force}

def freeStress (K : Set Plane) (T : Evolution) (a q : ℝ) (F : Force)
    (t : ℝ) : X (exterior K a) q :=
  if 0 < t then pack (exterior K a) q (T.divergence a 0 t 0 F) else 0

/-- Fixed-domain qualitative orbit measurability after extension by
zero to nonpositive lags. -/
def Orbits (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ q : ℝ, 2 ≤ q → ∀ [Fact (1 ≤ ENNReal.ofReal q)],
    ∀ F : Force, MemLp F (ENNReal.ofReal q) (dx (exterior K a)) →
      StronglyMeasurable (freeStress K T a q F)

structure Inputs (K : Set Plane) (T : Evolution) (P : Projection) (a q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] : Prop where
  scale : a ∈ Ioc (0:ℝ) (1/4)
  high : 2 ≤ q
  laws : Laws K T P
  orbits : Orbits K T
  lag : ∀ s t : ℝ, s < t → ∀ F : Force, MemLp F (ENNReal.ofReal q) (dx (exterior K a)) →
    T.divergence a 0 t s F =ᵐ[dx (exterior K a)] T.divergence a 0 (t-s) 0 F

namespace Inputs
variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)
include D

omit D in
private theorem zero_speed : MeasurableSpeed 0 :=
  ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩

theorem stress_sol (hst : s < t) (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    Solenoidal (exterior K a) (T.divergence a 0 t s F) :=
  (D.laws.composition.2 q D.high a D.scale 0 zero_speed s t hst F hf).2.1

theorem estimate : ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, s < t →
    ∀ F : Force, MemLp F (ENNReal.ofReal q) (dx (exterior K a)) →
    eLpNorm (T.divergence a 0 t s F) (ENNReal.ofReal q) (dx (exterior K a)) ≤
      ENNReal.ofReal (C * (t-s) ^ (-(1/2:ℝ))) * tensorNorm (exterior K a) F (ENNReal.ofReal q) := by
  have hq := one_lt_two.trans_le D.high
  have hqp := Real.HolderConjugate.conjExponent hq
  obtain ⟨A,hA,hP⟩ := D.laws.helmholtz _ hqp.symm.lt
  obtain ⟨B,hB,hG⟩ := D.laws.stokes.1 true _ hqp.symm.lt _ le_rfl (conj_le_two D.high)
  refine ⟨A*B,by positivity,?_⟩
  intro s t ht F hF
  have : SigmaFinite (dx (exterior K a)) := by unfold dx; infer_instance
  have hm := (D.laws.composition.2 q D.high a D.scale 0 zero_speed s t ht F hF).1
  apply norm_le_of_test hqp hm
  intro g hg hi
  obtain ⟨hp,hs,hb⟩ := hP a D.scale g hg
  have h := hG a D.scale s t ht _ hp hs
  have he : decay (t-s) (Real.conjExponent q)
      (ENNReal.ofReal (Real.conjExponent q)) (loss true) = (t-s) ^ (-(1/2:ℝ)) := by
    simp [decay, loss, ENNReal.toReal_ofReal hqp.symm.nonneg]
  rw [he] at h
  have hi' := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.eLpNorm_lt_top)
  have hd := (D.laws.duality a D.scale 0 zero_speed s t ht q D.high q le_rfl g hg).2 F hF hi
  change ‖pairing (exterior K a) (T.divergence a 0 t s F) g‖ₑ ≤ _
  simp only [frozen] at hd
  rw [hd,eNorm_neg]
  refine (tensor_pairing_le hqp hF hi').trans
    ((mul_le_mul_right (h.trans (mul_le_mul_right hb _)) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A*B), ENNReal.ofReal_mul hB.le,
    ENNReal.ofReal_mul hA.le]
  ac_rfl

theorem stress_mem (ht : s < t) (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    MemLp (T.divergence a 0 t s F) (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨_,_,h⟩ := D.estimate
  exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_two.trans_le D.high))).mpr
    ((h s t ht F hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (matrix_memLp hf).eLpNorm_lt_top))

theorem free_ae (ht : 0 < t) (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    ⇑(freeStress K T a q F t) =ᵐ[dx (exterior K a)] T.divergence a 0 t 0 F := by
  rw [freeStress,ite_eq_left ht]
  exact pack_ae (D.stress_mem ht hf)

theorem column_eq (ht : s < t) (x : X (exterior K a) q) :
    ⇑(columnOp K T a q t s x) =ᵐ[dx (exterior K a)] T.divergence a 0 t s (column x) := by
  rw [columnOp,ite_eq_left ht]
  exact pack_ae (D.stress_mem ht (column_size _ _ _ (Lp.memLp x)).1)

theorem col_pair (ht : s < t) {g : Field}
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)))
    (x : X (exterior K a) q) :
    pairing (exterior K a) (columnOp K T a q t s x) g =
      -pairing (exterior K a) x (Dx 0 (T.forward a 0 t s (P a g))) := by
  let := (Real.HolderConjugate.conjExponent (one_lt_two.trans_le D.high)).ennrealOfReal
  have hf := (column_size _ _ _ (Lp.memLp x)).1
  have hi := memLp_one_iff_integrable.mp
    ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 (D.stress_mem ht hf) hg)
  have hd := (D.laws.duality a D.scale 0 zero_speed s t ht q D.high q le_rfl g hg).2 _ hf hi
  refine Eq.trans (b := pairing (exterior K a) (T.divergence a 0 t s (column x)) g) ?_ ?_
  · exact integral_congr_ae ((D.column_eq ht x).mono fun _ h => by dsimp; rw [h])
  · simpa [frozen, pair, column, grad, Fin.sum_univ_two, pairing] using hd


theorem linear (ht : s < t) : IsLinearMap ℝ (columnOp K T a q t s) := by
  have hq := one_lt_two.trans_le D.high
  have hqp := Real.HolderConjugate.conjExponent hq
  have act (g : Field) (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
      ∃ L : X (exterior K a) q →L[ℝ] ℝ, ∀ x,
        observe hq hg (columnOp K T a q t s x) = L x := by
    obtain ⟨_,_,hP⟩ := D.laws.helmholtz _ hqp.symm.lt
    obtain ⟨hp,hs,_⟩ := hP a D.scale g hg
    obtain ⟨_,_,hG⟩ := D.laws.stokes.1 true _ hqp.symm.lt _ le_rfl (conj_le_two D.high)
    have hz : MemLp (Dx 0 (T.forward a 0 t s (P a g))) (ENNReal.ofReal (Real.conjExponent q))
        (dx (exterior K a)) :=
      (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hqp.symm.pos)).mpr
        (((dx_norm_le 0 _ _ _).trans (hG a D.scale s t ht _ hp hs)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.eLpNorm_lt_top))
    refine ⟨-observe hq hz, fun x => ?_⟩
    rw [observe_ae _ hg (x := columnOp K T a q t s x) EventuallyEq.rfl, D.col_pair ht hg]
    exact congrArg Neg.neg (observe_ae hq hz (x := x) EventuallyEq.rfl).symm
  constructor
  · intro x y
    apply ext_of_observe hq
    intro g hg
    obtain ⟨L,h⟩ := act g hg
    rw [map_add,h,h,h,map_add]
  · intro c x
    apply ext_of_observe hq
    intro g hg
    obtain ⟨L,h⟩ := act g hg
    rw [map_smul,h,h,map_smul]

theorem column_estimate {C : ℝ} (hC : 0 < C) (ht : s < t)
    (h : ∀ F : Force, MemLp F (ENNReal.ofReal q) (dx (exterior K a)) →
      eLpNorm (T.divergence a 0 t s F) (ENNReal.ofReal q) (dx (exterior K a)) ≤
        ENNReal.ofReal (C * (t-s) ^ (-(1/2:ℝ))) * tensorNorm (exterior K a) F (ENNReal.ofReal q))
    (x : X (exterior K a) q) :
    ‖columnOp K T a q t s x‖ ≤ C * (t-s) ^ (-(1/2:ℝ)) * ‖x‖ := by
  obtain ⟨hf,he⟩ := column_size _ _ _ (Lp.memLp x)
  have hh := h _ hf
  rw [he] at hh
  rw [Lp.norm_def, eLpNorm_congr_ae (D.column_eq ht x), Lp.norm_def]
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top x)) hh
  have := sub_pos.mpr ht
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'

theorem bounded (t s : ℝ) : IsBoundedLinearMap ℝ (columnOp K T a q t s) := by
  by_cases ht : s < t
  · obtain ⟨C,hC,h⟩ := D.estimate
    have := sub_pos.mpr ht
    exact (D.linear ht).with_bound _ (D.column_estimate hC ht (h s t ht))
  · have he : columnOp K T a q t s = fun _ => 0 := funext fun _ => ite_eq_right ht
    rw [he]
    exact IsBoundedLinearMap.zero

def op (t s : ℝ) : X (exterior K a) q →L[ℝ] X (exterior K a) q :=
  (D.bounded t s).toContinuousLinearMap _

theorem op_ae (hst : s < t) (x : X (exterior K a) q) :
    ⇑(D.op t s x) =ᵐ[dx (exterior K a)] T.divergence a 0 t s (column x) :=
  D.column_eq hst x

def kernel (d : Speed) (t s : ℝ) := d s • D.op t s

theorem kernel_apply (d : Speed) (t s : ℝ) (x : X (exterior K a) q) :
    D.kernel d t s x = d s • D.op t s x := rfl

theorem op_lag (t s : ℝ) (x : X (exterior K a) q) :
    D.op t s x = freeStress K T a q (column x) (t-s) := by
  by_cases ht : s < t
  · have hf := (column_size _ _ _ (Lp.memLp x)).1
    exact Lp.ext ((D.op_ae ht x).trans ((D.lag s t ht _ hf).trans
      (D.free_ae (sub_pos.mpr ht) hf).symm))
  · change columnOp K T a q t s x = _
    rw [columnOp,ite_eq_right ht,freeStress,ite_eq_right (mt sub_pos.mp ht)]

theorem action (hd : VolterraSpace.Drift d) : VolterraSolve.Action (D.kernel d) := by
  intro x
  have h := D.orbits a D.scale q D.high _ (column_size _ _ _ (Lp.memLp x)).1
  simp only [kernel_apply, op_lag]
  exact (hd.1.comp measurable_snd).stronglyMeasurable.smul
    (h.comp_measurable (measurable_fst.sub measurable_snd))

theorem bounds (hd : VolterraSpace.Drift d) (hf : MemLp F (ENNReal.ofReal q) (dx (exterior K a))) :
    ∃ C B, 0 < C ∧ B < (⊤ : ℝ≥0∞) ∧ VolterraSolve.KernelBound (D.kernel d) C ∧
    ∀ t : ℝ, 0 < t → ‖freeStress K T a q F t‖ₑ ≤ ENNReal.ofReal (C * t ^ (-(1/2:ℝ))) * B := by
  obtain ⟨C,hC,h⟩ := D.estimate
  refine ⟨C,_,hC,(matrix_memLp hf).eLpNorm_lt_top,?_,?_⟩
  · intro t u hu x
    rw [kernel_apply,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd.2 u)).trans
      (D.column_estimate hC hu.2 (h u t hu.2) x)
  · intro t ht
    rw [Lp.eNorm_def, eLpNorm_congr_ae (D.free_ae ht hf)]
    simpa only [sub_zero,tensorNorm] using h 0 t ht F hf

end Inputs
end Finn.DuhamelColumn
