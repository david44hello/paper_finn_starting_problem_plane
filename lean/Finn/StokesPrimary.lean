-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ClassicalBuild
public import Finn.StokesReciprocity
public import Finn.StokesExtendSymmetry
public import Finn.StokesStressFinish
public import Finn.StokesLp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ClassicalData

variable {K : Set Plane} {S : FixedDomain.Semigroup} {P : Field → Field}

/-- Fixed-domain data for the numbered statements. The equations and
continuity concern velocity only. The family of stress responses is
constructed by completion and is not supplied with the data. -/
structure Initial (K : Set Plane) (S : FixedDomain.Semigroup) (P : Field → Field) : Prop
    extends BaseVelocity K (seed S P) where
  subtract : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ τ > 0, ∀ p : ℝ, 2 < p →
    StokesLp.Subtractive (exterior K a) p (vel (seed S P) a τ)
  agrees : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ τ > 0, ∀ p : ℝ, 2 < p → ∀ f,
    let Ω := exterior K a
    MemLp f (ENNReal.ofReal p) (dx Ω) → Solenoidal Ω f →
      (seed S P).stokesAt a τ f =ᵐ[dx Ω] vel (seed S P) a τ f
  orthogonal : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ f, MemLp f 2 (dx (exterior K a)) →
    ∀ g, Datum (exterior K a) g →
      pairing (exterior K a) ((seed S P).projection a f) g = pairing (exterior K a) f g
  equation : StokesConsequences.VelocityLaw K (seed S P).raw
  parts_two : StokesConsequences.Transverse K (seed S P).raw
  strong : DuhamelTrace.StokesVelocity K (seed S P).raw
  continuous : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ τ > 0, ∀ q : ℝ, 1 < q → q ≤ 2 →
    ∀ f, VolterraSpace.Good (exterior K a) q f →
      ContinuousOn ((seed S P).stokesAt a τ f) (exterior K a)
  smooth : ∀ a ∈ Ioc (0:ℝ) (1/4), ∃ (Y : Type) (_ : NormedAddCommGroup Y)
    (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
      Nonempty (InteriorLift.Smoothing K ((build K S P).evolution K) (build K S P).projection a Y)

/-- For the linear statements we use a derivative estimate directly.
In Theorem 1 the L⁸ hypothesis supplies it. -/
structure Primary (K : Set Plane) (S : FixedDomain.Semigroup) (P : Field → Field) : Prop
    extends Initial K S P where
  four : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ k : ℝ, 0 < k →
    InteriorFour.Stokes24 K ((build K S P).evolution K) a k

open FixedDomain VolterraSpace

local instance : Fact (1 ≤ ENNReal.ofReal 2) := exponent_fact one_lt_two

theorem Initial.forward (K : Set Plane) (S : FixedDomain.Semigroup) (P : Field → Field) (a : ℝ) :
    ((build K S P).evolution K).forward a 0 = (seed S P).raw.forward a 0 :=
  VolterraSelect.zero_run K (build K S P).raw (build K S P).projection a

/-- After half the elapsed time a solenoidal low-exponent velocity is
already in L². Smooth on the second half and identify the continuous
representative on the open exterior. -/
theorem Initial.interior (H : Initial K S P) {a t q : ℝ} {f : Field}
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < t) (hq : 1 < q) (hq' : q ≤ 2)
    (hf : Good (exterior K a) q f) :
    ContDiffOn ℝ 1 ((seed S P).stokesAt a t f) (exterior K a) := by
  let D := seed S P
  let u := t/2
  have hu := half_pos ht
  let g := D.raw.forward a 0 u 0 f
  have hS := StokesLp.estimates H.toBaseVelocity
  have hP := StokesLp.projection H.toBaseVelocity
  have L := H.restart a ha q hq hq'
  obtain ⟨A,_,hA⟩ := hS.1 false q hq 2 hq' le_rfl
  have hg : Good (exterior K a) 2 g :=
    ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 2)).ne').mpr
      ((hA a ha 0 u hu f hf.1 hf.2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top)),L.solenoidal u hu f hf⟩
  obtain ⟨Y,_,_,_,⟨W⟩⟩ := H.smooth a ha
  let x := hg.1.toLp g
  obtain ⟨w,hw,hc⟩ := W.regular (W.action u x)
  rw [W.agrees u hu x] at hw
  have e : projected K ((build K S P).evolution K) (build K S P).projection a 2 false 0 u x =
      free K D.raw a 2 false 0 (D.projection a x) u := by
    unfold projected free
    rw [Initial.forward]
    rfl
  rw [e] at hw
  have hproj := projection_good hP one_lt_two ha x
  have h₁ := (H.restart a ha 2 one_lt_two le_rfl).projected u hu g x hg hg.1.coeFn_toLp false 0
  have h₂ := L.semigroup u u hu hu f hf false 0
  rw [show u + u = t from add_halves t] at h₂
  have he := ((hw.trans (free_ae hS one_lt_two le_rfl ha hproj hu false 0)).trans
    h₁).trans h₂
  change w =ᵐ[dx (exterior K a)] (seed S P).stokesAt a (t-0) f at he
  rw [sub_zero] at he
  exact hc.congr (Measure.eqOn_open_of_ae_eq he (VolterraBridge.open_domain H.body a)
    hc.continuousOn (H.continuous a ha t ht q hq hq' f hf)).symm

theorem Primary.regular (H : Primary K S P) :
    InteriorLift.StokesRegular K ((build K S P).evolution K) (build K S P).projection := by
  refine ⟨?_,H.four,H.smooth⟩
  intro a ha s t hst q hq hq' f hf
  rw [Initial.forward]
  exact H.interior ha (sub_pos.mpr hst) hq hq' hf

theorem Initial.reciprocity (H : Initial K S P) : Reciprocity K (seed S P) :=
  StokesExtendSymmetry.full H.toBaseVelocity H.orthogonal
    (StokesReciprocity.symmetric H.toBaseVelocity H.equation H.parts_two H.strong)

/-- The projected velocities preserve the divergence and weak normal
condition for every exponent, by strong convergence on gradient tests. -/
theorem Initial.normal_velocity (H : Initial K S P) {a τ p : ℝ} {f : Field}
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < τ) (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p) (dx (exterior K a))) :
    Solenoidal (exterior K a) (vel (seed S P) a τ f) := by
  have h := StokesLp.extension H.toBaseVelocity H.reciprocity ha ht hp (H.subtract a ha τ ht p)
  obtain ⟨hm,u,hu,_,hl⟩ := h f hf
  refine StokesStressClose.solenoidal_limit hp hm (fun n => (h _ (hu n).1).1) ?_ hl
  intro n
  obtain ⟨_,_,hP⟩ := StokesLp.projection H.toBaseVelocity 2 one_lt_two
  obtain ⟨hw,hs,_⟩ := hP a ha (u n) (by simpa only [ENNReal.ofReal_ofNat] using (hu n).2)
  simpa only [vel,Data.raw,sub_zero] using
    (H.restart a ha 2 one_lt_two le_rfl).solenoidal τ ht _ ⟨hw,hs⟩

theorem Initial.velocity (H : Initial K S P) (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (τ : ℝ) (ht : 0 < τ) (p : ℝ) (hp : 2 ≤ p) (f : Field) :
    let Ω := exterior K a
    MemLp f (ENNReal.ofReal p) (dx Ω) → Solenoidal Ω f →
    Solenoidal Ω ((seed S P).stokesAt a τ f) ∧
      (seed S P).stokesAt a τ f =ᵐ[dx Ω] vel (seed S P) a τ f := by
  intro Ω hf hs
  have he : (seed S P).stokesAt a τ f =ᵐ[dx Ω] vel (seed S P) a τ f := by
    rcases hp.eq_or_lt with h|h
    · subst p
      simpa only [Window.component, Bool.false_eq_true,↓reduceIte,Data.raw,sub_zero,vel] using
        ((H.restart a ha 2 one_lt_two le_rfl).projected τ ht f f ⟨hf,hs⟩ EventuallyEq.rfl false 0).symm
    exact H.agrees a ha τ ht p h f hf hs
  refine ⟨?_,he⟩
  intro φ hφ
  refine Eq.trans (integral_congr_ae ?_) (H.normal_velocity ha ht (one_lt_two.trans_le hp) hf φ hφ)
  filter_upwards [he] with y hy
  rw [hy]

theorem Initial.hilbert (H : Initial K S P) : Symmetric K (seed S P) := by
  have he := H.reciprocity
  refine ⟨⟨H.toBaseVelocity,?_,?_,H.velocity⟩,he⟩
  · intro a ha t ht q hq hq' f hf
    obtain ⟨_,_,h⟩ := StokesLp.projection H.toBaseVelocity q hq
    obtain ⟨hm,hs,_⟩ := h a ha f hf
    exact H.interior ha ht hq hq' ⟨hm,hs⟩
  · intro a ha t ht q hq
    exact StokesLp.extension H.toBaseVelocity he ha ht hq (H.subtract a ha t ht q)

theorem Primary.equations (H : Primary K S P) : Equations K (build K S P) := by
  have hf := complete_fixed H.hilbert
  have he (a : ℝ) : ((build K S P).evolution K).forward a 0 = (seed S P).raw.forward a 0 :=
    VolterraSelect.zero_run K (build K S P).raw (build K S P).projection a
  refine ⟨⟨hf,H.regular⟩,?_,?_⟩
  · intro a ha f hm hs
    dsimp only
    rw [he a]
    exact H.equation a ha f hm hs
  intro a ha f hf t ht
  dsimp only
  rw [he a]
  exact H.parts_two a ha f hf t ht

end Finn.ClassicalData
