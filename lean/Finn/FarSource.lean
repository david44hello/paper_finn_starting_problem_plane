-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceProduct

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! ## Corrected velocity and stress sources in Lemmas 5 and 9

* `linear` uses window smoothing to obtain finite annular L⁶ norms.
  `linear_of_six` only needs membership on each annulus slice.
  `lemma5` accepts the annular streams of Finn.Vorticity directly.
* `LinearResult.pastBounds` packages the coefficient estimates for a
  terminal time. Use `Coefficients.Past.first_delay`, `second_delay` and
  `masses` for the change to positive time delays. `Bound` includes
  support, MemLp and the spatial estimate, with `Bound.local_le` for
  the restricted norm and `Bound.mass` for the absolute integral.
* `energy` specializes to EnergyData.Valid. `EnergyBounds.mixed` gives
  the corresponding iterated L² estimates in terms of Split.size.
* `LinearResult.mean_split` and `EnergyResult.mean_split` separate the
  two finite pairings in the distributional time derivative of the mean.
  `Equations.positive` is the tested equality with the explicit primitive.
  `Equations.tested` spells it out using precisely the coefficient fields
  supplied to the convolution step. No whole-plane evolution identity,
  inverse curl estimate or convolution bound is assumed here.
* The additional `joint_fields` corollaries use the `Families` properties
  of the two spatial solvers to get joint space-time measurability.
  `EnergyBounds.product` then supplies actual product-space L² membership.
-/

/-- Fixed spatial inputs. The solution carries the Duhamel equation,
while the weak momentum equation is supplied separately. -/
theorem linear_of_six (L : PlaneStreams 4 6) (b : Bogovskii 3) :
    ∃ ζ ρ, ∃ C : ℝ, 0 < C ∧ ∀ {K T E} {P : Trajectory},
      Body K → Lift E → P.Solution K T E →
      Momentum (exterior K P.a) P.I P.h P.v P.F →
      (∀ s ∈ P.I, MemLp (P.v s) 6 (dx annulus)) →
      LinearResult K T E P ζ ρ (linearStream L K E P)
        (primitive b ζ ρ P.h P.v P.F) (ENNReal.ofReal C) := by
  obtain ⟨ζ, ρ, D, hc, hr, C, hC, hle⟩ := fixed_data b six_three L.finite
  refine ⟨ζ, ρ, C, hC, ?_⟩
  intro K T E P hK hE hp hm hv
  exact solution hK hp hm hc hr b L.finite
    (fun s hs => linear_potential L hK hE hp hs (hv s hs)) hv hle

/-- Lemma 5 through the tested positive-order equation, with all
annular and forcing bounds uniform in the solution and terminal time. -/
theorem linear {K : Set Plane} {T : Evolution} {E : Field} {Q : Window.Projection}
    (hK : Body K) (hE : Lift E) (hw : Window K T) (hq : Window.Helmholtz K Q)
    (hid : Smoothing.Projected K T Q) (L : PlaneStreams 4 6) (b : Bogovskii 3) :
    ∃ ζ ρ, ∃ C : ℝ, 0 < C ∧ ∀ P : Trajectory, P.Solution K T E →
      Momentum (exterior K P.a) P.I P.h P.v P.F →
      (∀ t, P.annulus t < ⊤) ∧
      LinearResult K T E P ζ ρ (linearStream L K E P)
        (primitive b ζ ρ P.h P.v P.F) (ENNReal.ofReal C) := by
  obtain ⟨ζ, ρ, C, hC, h⟩ := linear_of_six L b
  refine ⟨ζ, ρ, C, hC, ?_⟩
  intro P hp hm
  have ha := Smoothing.alpha_lt_top hK hE hw hq hid P hp
  have hf (t : ℝ) := (LinearApply.annulus_le_α hK hp t).trans_lt ha
  exact ⟨hf, h hK hE hp hm (fun s hi => (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
    ((annulus_le P hi le_rfl).trans_lt (hf s)))⟩

/-- Lemma 9 through the same equation. The data already supply
momentum, zero flux, integrability and the initial condition. -/
theorem energy (L : PlaneStreams 2 2) (b : Bogovskii 2) :
    ∃ ζ ρ, ∃ C : ℝ, 0 < C ∧ ∀ {K} {P : EnergyData}, Body K → P.Valid K →
      EnergyResult K P ζ ρ (energyStream L K P)
        (primitive b ζ ρ P.h P.z P.f) L.cost (ENNReal.ofReal C) := by
  obtain ⟨ζ, ρ, C, hC, h⟩ := lemma9 b L.finite
  exact ⟨ζ, ρ, C, hC, fun hK hp => h hK hp _ fun _ => energy_potential L hK hp⟩

/-- Real-valued spatial norm on the annulus. Finiteness is required
before conversion, and membership is retained in the conclusion. -/
theorem Bound.real {p A : ℝ≥0∞} {f : Scalar} {C : ℝ}
    (hb : Bound p f (ENNReal.ofReal C * A)) (hC : 0 ≤ C) (hA : A < ⊤) :
    MemLp f p (dx annulus) ∧ lpNorm f p (dx annulus) ≤ C * A.toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA).ne hb.local_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h
  exact ⟨hb.mem.restrict _, h⟩

/-- In particular the original time supremum and Z norm control every
coefficient with the same real constant. The first derivatives are only
needed almost everywhere in the history. -/
theorem LinearResult.real {K : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
    {ζ ρ : Scalar} {ψ : ℝ → Scalar} {B : Flow} {C t : ℝ}
    (hr : LinearResult K T E P ζ ρ ψ B (ENNReal.ofReal C)) (hC : 0 ≤ C)
    (hp : P.Solution K T E) (ht : t ∈ P.I) (ha : P.annulus t < ⊤) :
    (∀ s ≤ t, lpNorm (q' ζ ρ P.v ψ s) 3 (dx annulus) ≤ C * (P.annulus t).toReal ∧
      ∀ i j, lpNorm (b₂' ζ ρ P.v ψ i j s) 3 (dx annulus) ≤ C * (P.annulus t).toReal) ∧
    (∀ᵐ s : ℝ, s ≤ t → ∀ i, lpNorm (b₁' ζ ρ P.h P.v P.F ψ B i s) 3 (dx annulus) ≤
      C * ((P.annulus t).toReal + (P.Z K).toReal)) := by
  have hf := hr.pastBounds t ht
  have hz := hp.2.2.2.2.2.2.2.1
  constructor
  · intro s hs
    have hv := hf.velocity s hs
    exact ⟨(hv.error.real hC ha).2, fun i j => ((hv.second i j).real hC ha).2⟩
  filter_upwards [hf.first] with s hs
  intro hst i
  rw [← ENNReal.toReal_add ha.ne hz.ne]
  exact ((hs hst i).real hC (ENNReal.add_lt_top.mpr ⟨ha,hz⟩)).2

end Finn.FarSource
