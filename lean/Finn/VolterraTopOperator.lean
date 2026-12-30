-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraTopStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraTop
open Window

/-! Realize the Stokes column operator on the Lᵠ quotient. Duality both
identifies its action on representatives and proves linearity. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q t s : ℝ} {f g : Field}

open Classical in
def pack (Ω : Set Plane) (q : ℝ) (f : Field) : X Ω q :=
  if h : MemLp f (ENNReal.ofReal q) (dx Ω) then h.toLp f else 0

theorem pack_ae (hf : MemLp f (ENNReal.ofReal q) (dx Ω)) :
    ⇑(pack Ω q f) =ᵐ[dx Ω] f := by
  rw [pack, dite_eq_left hf]
  exact hf.coeFn_toLp

def free (K : Set Plane) (T : Evolution) (a q : ℝ) (f : Field) (t : ℝ) :
    X (exterior K a) q :=
  if 0 < t then pack (exterior K a) q (T.forward a 0 t 0 f) else 0

def columnOp (K : Set Plane) (T : Evolution) (a q t s : ℝ) (x : X (exterior K a) q) :
    X (exterior K a) q :=
  if s < t then pack (exterior K a) q (T.divergence a 0 t s (column x)) else 0

theorem Laws.free_ae (H : Laws K T P) (hq : 2 < q) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (hf : Good (exterior K a) q f) (ht : 0 < t) :
    ⇑(free K T a q f t) =ᵐ[dx (exterior K a)] T.forward a 0 t 0 f := by
  obtain ⟨_, _, h⟩ := H.diagonal hq
  rw [free, ite_eq_left ht]
  exact pack_ae ((memLp_iff_eLpNorm_of_ne_zero
    (ENNReal.ofReal_pos.mpr (show 0 < q by linarith)).ne').mpr
      (((h a ha 0 t ht f hf.1).1 hf.2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top)))

theorem Laws.column_mem (H : Laws K T P) (hq : 2 < q) (ha : a ∈ Ioc (0 : ℝ) (1/4))
    (ht : s < t) (hf : MemLp f (ENNReal.ofReal q) (dx (exterior K a))) :
    MemLp (T.divergence a 0 t s (column f)) (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨_, _, h⟩ := H.diagonal hq
  exact (memLp_iff_eLpNorm_of_ne_zero
    (ENNReal.ofReal_pos.mpr (show 0 < q by linarith)).ne').mpr
      ((h a ha s t ht f hf).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

variable [Fact (1 ≤ ENNReal.ofReal q)]

def observe (hq : 1 < q)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx Ω)) : X Ω q →L[ℝ] ℝ := by
  let hqp := Real.HolderConjugate.conjExponent hq
  let := hqp.ennrealOfReal
  let := exponent_fact hqp.symm.lt
  exact ((innerSL ℝ (E := Vec)).lpPairing (dx Ω) (ENNReal.ofReal q)
    (ENNReal.ofReal (Real.conjExponent q))).flip (hg.toLp g)

theorem observe_ae (hq : 1 < q)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx Ω))
    {x : X Ω q} (hx : ⇑x =ᵐ[dx Ω] f) :
    observe hq hg x = pairing Ω f g := by
  let := exponent_fact (Real.HolderConjugate.conjExponent hq).symm.lt
  let := (Real.HolderConjugate.conjExponent hq).ennrealOfReal
  rw [observe, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hx, hg.coeFn_toLp] with y hy hy'
  rw [hy, hy']
  rfl

theorem ext_of_observe (hq : 1 < q) {x y : X Ω q}
    (h : ∀ g : Field, ∀ hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx Ω),
      observe hq hg x = observe hq hg y) : x = y := by
  let : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have hqp := Real.HolderConjugate.conjExponent hq
  apply sub_eq_zero.mp
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  apply (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hqp.pos).ne').mp
  apply nonpos_iff_eq_zero.mp
  apply norm_le_of_test hqp (Lp.memLp _).aestronglyMeasurable
  intro g hg _
  have hh := observe_ae hq hg (x := x-y) EventuallyEq.rfl
  change ‖pairing Ω (x-y : X Ω q) g‖ₑ ≤ _
  rw [← hh, map_sub, h g hg, sub_self, eNorm_zero, zero_mul]

namespace Laws

private theorem adjoint_test (H : Laws K T P) (hq : 2 < q)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (ht : s < t)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    ∃ z : Field, ∃ hz : MemLp z (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)),
      ∀ (x : X (exterior K a) q) (f : Field), ⇑x =ᵐ[dx (exterior K a)] f →
        pairing (exterior K a) (T.divergence a 0 t s (column f)) g =
          -observe (by linarith : 1 < q) hz x := by
  have hqp := Real.HolderConjugate.conjExponent (by linarith : 1 < q)
  let := hqp.ennrealOfReal
  obtain ⟨_, _, hP⟩ := H.helmholtz _ hqp.symm.lt
  obtain ⟨hp, hs, _⟩ := hP a ha _ hg
  obtain ⟨_, _, hG⟩ := H.stokes.1 true _ hqp.symm.lt _ le_rfl (conj_le_two hq.le)
  let z := Dx 0 (T.forward a 0 t s (P a g))
  have hz : MemLp z (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) := by
    apply (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hqp.symm.pos).ne').mpr
    exact ((dx_norm_le 0 _ _ _).trans (hG a ha s t ht _ hp hs)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.eLpNorm_lt_top)
  refine ⟨z, hz, ?_⟩
  intro x f hx
  have hf := (Lp.memLp x).ae_eq hx
  have hi := memLp_one_iff_integrable.mp
    ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 (H.column_mem hq ha ht hf) hg)
  have h0 : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have hd := (H.duality a ha 0 h0 s t ht q hq.le q le_rfl g hg).2 _
    (column_size f _ _ hf).1 hi
  rw [observe_ae _ hz hx]
  simpa [frozen, pair, column, grad, Fin.sum_univ_two, pairing, z] using hd

theorem column_ae (H : Laws K T P) (hq : 2 < q)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (ht : s < t) {x : X (exterior K a) q}
    (hx : ⇑x =ᵐ[dx (exterior K a)] f) :
    ⇑(columnOp K T a q t s x) =ᵐ[dx (exterior K a)] T.divergence a 0 t s (column f) := by
  rw [columnOp, ite_eq_left ht]
  have hf := H.column_mem hq ha ht ((Lp.memLp x).ae_eq hx)
  suffices pack (exterior K a) q (T.divergence a 0 t s (column x)) =
      pack (exterior K a) q (T.divergence a 0 t s (column f)) by
    rw [this]
    exact pack_ae hf
  apply ext_of_observe (by linarith : 1 < q)
  intro g hg
  obtain ⟨_, _, h⟩ := H.adjoint_test hq ha ht hg
  rw [observe_ae _ hg (pack_ae (H.column_mem hq ha ht (Lp.memLp x))),
    observe_ae _ hg (pack_ae hf), h x _ EventuallyEq.rfl, h x f hx]

theorem column_linear (H : Laws K T P) (hq : 2 < q)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (ht : s < t) :
    IsLinearMap ℝ (columnOp K T a q t s) := by
  have hq' : 1 < q := by linarith
  have act (g : Field) (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
      ∃ L : X (exterior K a) q →L[ℝ] ℝ, ∀ x,
        observe hq' hg (columnOp K T a q t s x) = L x := by
    obtain ⟨_, hz, h⟩ := H.adjoint_test hq ha ht hg
    refine ⟨-observe hq' hz, fun x => ?_⟩
    rw [observe_ae _ hg (H.column_ae hq ha ht (x := x) EventuallyEq.rfl)]
    exact h x _ EventuallyEq.rfl
  constructor
  · intro x y
    apply ext_of_observe hq'
    intro g hg
    obtain ⟨L, h⟩ := act g hg
    rw [map_add, h, h, h, map_add]
  · intro c x
    apply ext_of_observe hq'
    intro g hg
    obtain ⟨L, h⟩ := act g hg
    rw [map_smul, h, h, map_smul]

end Laws
end Finn.VolterraTop
