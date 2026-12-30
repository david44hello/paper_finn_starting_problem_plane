-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ClassicalDiagonal
public import Finn.HolderTests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ClassicalData

open FixedDomain

variable {K : Set Plane} {D : Data} {a q r s t : ℝ} {F : Force}

def Acts (K : Set Plane) (D : Data) (a t s q : ℝ) (R : Force → Field) :=
  Divergence (exterior K a) (ENNReal.ofReal q) (vel D a (t-s)) R

/-- At every admissible pair of exponents the limiting fields have
the same scalar pairings on compact tests. -/
theorem compatible (H : Symmetric K D) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hst : s < t)
    (hq : 2 ≤ q) (hr : 2 ≤ r) {R S : Force → Field}
    (hR : Acts K D a t s q R) (hS : Acts K D a t s r S)
    (hF : MemLp F (ENNReal.ofReal q) (dx (exterior K a)))
    (hF' : MemLp F (ENNReal.ofReal r) (dx (exterior K a))) :
    R F =ᵐ[dx (exterior K a)] S F := by
  have : IsLocallyFiniteMeasure (dx (exterior K a)) := by unfold dx; infer_instance
  have h₁ := one_lt_two.trans_le hq
  have h₂ := one_lt_two.trans_le hr
  apply Holder.ae_of_tests (VolterraBridge.open_domain H.body a)
    ((hR F hF).1.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal h₁.le))
    ((hS F hF').1.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal h₂.le))
  intro g hg
  rw [ClassicalDiagonal.stress_pair_of_extension H ha hst hq hR hF
    (ClassicalDiagonal.test_mem hg _),ClassicalDiagonal.stress_pair_of_extension H ha hst hr hS
      hF' (ClassicalDiagonal.test_mem hg _)]

def ExistsAt (K : Set Plane) (D : Data) (a t s : ℝ) (F : Force) (v : Field) : Prop :=
  ∃ (q : ℝ) (R : Force → Field), 2 ≤ q ∧ Acts K D a t s q R ∧
    MemLp F (ENNReal.ofReal q) (dx (exterior K a)) ∧ v = R F

open Classical in
def stress (K : Set Plane) (D : Data) (a t s : ℝ) (F : Force) : Field :=
  if h : ∃ v, ExistsAt K D a t s F v then h.choose else 0

theorem chosen (H : Symmetric K D) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hst : s < t)
    (hq : 2 ≤ q) {R : Force → Field} (hR : Acts K D a t s q R) :
    Acts K D a t s q (stress K D a t s) := by
  intro F hF
  have he : ∃ v, ExistsAt K D a t s F v := ⟨R F,q,R,hq,hR,hF,rfl⟩
  have heq : R F =ᵐ[dx (exterior K a)] stress K D a t s F := by
    rw [stress,dite_eq_left he]
    obtain ⟨r,S,hr,hS,hf',h⟩ := he.choose_spec
    rw [h]
    exact compatible H ha hst hq hr hR hS hF hf'
  obtain ⟨hm,hs,U,hU,hl,hu⟩ := hR F hF
  refine ⟨hm.ae_eq heq,?_,U,hU,hl,hu.congr fun n => eLpNorm_congr_ae
    (EventuallyEq.rfl.sub heq)⟩
  intro φ hφ
  refine Eq.trans (integral_congr_ae ?_) (hs φ hφ)
  filter_upwards [heq] with y hy
  rw [hy]

/-- Only the velocity semigroup and the projection enter the construction.
Any supplied stress field in D is ignored. -/
def completed (K : Set Plane) (D : Data) : Data :=
  { D with stress := stress K D }

end Finn.ClassicalData
