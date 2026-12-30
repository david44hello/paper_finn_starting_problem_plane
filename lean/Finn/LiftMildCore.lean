-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

open EnergyTest RestEnergy

/-! Ordinary variational theory. Regular records only the energy space
and the representative. The solver below takes two locally L² loads on
the positive half-line with homogeneous boundary and initial data. -/

variable {K Ω : Set Plane} {E : Field} {h : Speed} {l a k : ℝ} {v z w : Flow}
  {F : Stress}

structure Regular (Ω : Set Plane) (z : Flow) : Prop where
  rest : ∀ t ≤ 0, z t = 0
  joint : AEStronglyMeasurable (Function.uncurry z) (volume.prod (dx Ω))
  weak : WeakContinuous Ω z
  sol : ∀ t, Solenoidal Ω (z t)
  energy : ∀ k > 0, EnergyClass Ω z k

def Solver (K : Set Plane) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h : Speed, MeasurableSpeed h → ∀ b : Flow, ∀ F : Stress,
    let Ω := exterior K a
    (∀ k > 0, MemLp (Function.uncurry b) 2 (cylinder Ω k)) →
    (∀ k > 0, MemLp (Function.uncurry F) 2 (cylinder Ω k)) →
    ∃ z, Regular Ω z ∧ ∀ φ, Test Ω (Ioi 0) φ → Work Ω (density h z b F φ) 0

theorem Regular.datum (hz : Regular Ω z) (r : ℝ) : Datum Ω (z r) := by
  refine ⟨?_,hz.sol r⟩
  rcases le_total 0 r with hr|hr
  · exact hz.weak.1 r hr
  · rw [hz.rest r hr]; exact MemLp.zero

theorem Regular.sub (hz : Regular Ω z) (hw : Regular Ω w) : Regular Ω (z - w) := by
  refine ⟨fun r hr => by simp [hz.rest r hr,hw.rest r hr], hz.joint.sub hw.joint,
    EnergyUnique.continuous_sub hz.weak hw.weak, fun r => ?_, fun k hk =>
      EnergyUnique.energy_sub (hz.energy k hk) (hw.energy k hk)⟩
  simpa only [Pi.sub_apply,neg_one_smul,← sub_eq_add_neg] using!
    Lift.solenoidal_add_smul (hz.datum r) (hw.datum r) (-1)

theorem Regular.add (hz : Regular Ω z) (hw : Regular Ω w) : Regular Ω (z + w) := by
  simpa using hz.sub ((hw.sub hw).sub hw)

theorem Regular.admissible (hz : Regular Ω z) (hk : 0 < k) :
    ∃ D, Admissible Ω k z D := by
  obtain ⟨hm,hb,D,hd,ht⟩ := hz.energy k hk
  exact ⟨D,hm,hb,hd,ht,fun r _ => hz.sol r,fun g hg =>
    (hz.weak.2 g hg).mono Icc_subset_Ici_self⟩

theorem weak_add (hz : WeakContinuous Ω z) (hw : WeakContinuous Ω w) :
    WeakContinuous Ω (z + w) := by
  simpa using EnergyUnique.continuous_sub hz (EnergyUnique.continuous_sub
    (EnergyUnique.continuous_sub hw hw) hw)

theorem linear_regular (hh : Start h) (hE : Lift E) (hv : Linear Ω E h l F v) :
    Regular Ω (v + wall h l E) :=
  ⟨fun t ht => by simp [hv.rest t ht, wall, hh.2.2.1 t ht],
    hv.joint.add (wall_cont hh hE).aestronglyMeasurable, weak_add hv.weak (wall_weak hh hE),
    hv.sol,hv.energy⟩

def jump (Ω : Set Plane) (μ : Measure ℝ) (e : Field) (φ : Flow) :=
  -(∫ r, pairing Ω e (φ r) ∂μ)

/-- The forward change of unknown in the weak equation. -/
theorem linear_work (hK : Body K) (hE : Lift E) (hh : Start h)
    (hv : Linear (exterior K a) E h l F v) (φ : Flow) (hφ : Test (exterior K a) (Ioi 0) φ) :
    Work (exterior K a) (density h (v + wall h l E) (bulk h l E) F φ)
      (jump (exterior K a) (drive h hh).measure (l • E) φ) := by
  have h₀ : Work (exterior K a) (density h v 0 F φ) 0 := by
    have hm := hv.momentum φ hφ
    have he : density h v 0 F φ = fun p : ℝ × Plane =>
        inner ℝ (v p.1 p.2) (MildWeak.adj h φ p.1 p.2) - pair (F p.1 p.2) (grad (φ p.1) p.2) := by
      funext p
      simp [density, MildWeak.adj, MildWeak.time]
    rw [he]
    exact hm
  have he : density h (v + wall h l E) (bulk h l E) F φ =
      density h v 0 F φ + density h (wall h l E) (bulk h l E) 0 φ := by
    funext p
    simp [density, inner_add_left, pair]
    ring
  rw [he]
  simpa only [zero_add, jump] using h₀.add (wall_work (l := l) hK a hE hh hφ)

/-- Conversely, when the two forcing terms of the lift are present,
subtracting the wall gives exactly the unforced-body momentum equation. -/
theorem linear_of_work (hK : Body K) (hE : Lift E) (hh : Start h)
    (hz : Regular (exterior K a) z)
    (he : ∀ φ, Test (exterior K a) (Ioi 0) φ →
      Work (exterior K a) (density h z (bulk h l E) F φ)
        (jump (exterior K a) (drive h hh).measure (l • E) φ)) :
    Linear (exterior K a) E h l F (z - wall h l E) := by
  have hid (t : ℝ) : (z - wall h l E) t + (l * h t) • E = z t := sub_add_cancel _ _
  refine ⟨fun t ht => by simp [hz.rest t ht, wall, hh.2.2.1 t ht],
    hz.joint.sub (wall_cont hh hE).aestronglyMeasurable,
    EnergyUnique.continuous_sub hz.weak (wall_weak hh hE), ?_, ?_, ?_⟩
  · intro t
    rw [hid]
    exact hz.sol t
  · intro k hk
    simp_rw [hid]
    exact hz.energy k hk
  · intro φ hφ
    have hsub := (he φ hφ).sub (wall_work (l := l) hK a hE hh hφ)
    have hid' : density h z (bulk h l E) F φ - density h (wall h l E) (bulk h l E) 0 φ =
        fun p : ℝ × Plane => inner ℝ ((z - wall h l E) p.1 p.2) (MildWeak.adj h φ p.1 p.2) -
          pair (F p.1 p.2) (grad (φ p.1) p.2) := by
      funext p
      simp [density, MildWeak.adj, MildWeak.time, pair, inner_sub_left]
      ring
    rw [hid', jump, sub_self] at hsub
    exact hsub

theorem speed_start (hh : Start h) : MeasurableSpeed h :=
  ⟨hh.1.measurable,ShiftDrift.start_range hh⟩

end Finn.LiftMild
