-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestEnergy

open Carrier

variable {K : Set Plane} {T : Evolution} {E : Field} {a C e l : ℝ}
  {h : Speed} {v : Flow} {F : Stress}

def LocalFour (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, ∀ hh : Start h, ∀ l ∈ Icc (0:ℝ) 1,
    ∀ F, Load (exterior K a) F → forceSize (exterior K a) F < ⊤ →
    ∀ v, Linear (exterior K a) E h l F v →
    (whole a (drive h hh) v F l).Duhamel K T E →
      ∀ k > (0:ℝ), (⨆ t ∈ Iio k, eLpNorm (v t) 4 (dx (exterior K a))) < ⊤

def part (a : ℝ) (h : Speed) (hh : Start h) (l : ℝ) (F : Stress) (v : Flow) (k : ℝ) :
    Trajectory := ⟨a, drive h hh, Iio k, v, F, l⟩

theorem part_Z (K : Set Plane) (a : ℝ) (h : Speed) (hh : Start h) (l : ℝ)
    (F : Stress) (v : Flow) (k : ℝ) :
    (part a h hh l F v k).Z K ≤ forceSize (exterior K a) F :=
  iSup₂_le fun t _ => le_iSup (fun t => sizeZ (exterior K a) (F t)) t

theorem part_solution (hr : Representation K T E) (hm : LocalFour K T E)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : Start h) (hl : l ∈ Icc (0:ℝ) 1)
    (hF : Load (exterior K a) F) (hz : forceSize (exterior K a) F < ⊤)
    (hv : Linear (exterior K a) E h l F v) {k : ℝ} (hk : 0 < k) :
    (part a h hh l F v k).Solution K T E := by
  have hd := hr a ha h hh l hl F hF v hv
  have : SFinite (dx (exterior K a)) := by unfold dx; infer_instance
  refine ⟨ha,hl,⟨Or.inr ⟨k,rfl⟩, Or.inr ⟨0,?_,fun t ht => ⟨hv.rest t ht.2,hF.rest t ht.2⟩⟩⟩,
    hv.joint.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl),
    hF.joint.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl), fun t _ => hv.sol t,
    hm a ha h hh l hl F hF hz v hv hd k hk, (part_Z _ _ _ _ _ _ _ _).trans_lt hz, ?_⟩
  · simpa only [add_zero] using! hh
  · intro s _ t _ hst φ hφ
    exact hd s (mem_univ _) t (mem_univ _) hst φ hφ

/-- Apply Proposition 7 separately to every open half-line. No constant
in this estimate depends on the right endpoint. -/
theorem global_bounds (hr : Representation K T E) (hm : LocalFour K T E)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hb : LinearBound K T E a C e)
    (hh : Start h) (hl : l ∈ Icc (0:ℝ) 1)
    (hF : Load (exterior K a) F) (hz : forceSize (exterior K a) F < ⊤)
    (hv : Linear (exterior K a) E h l F v) :
    flowSize (exterior K a) v ≤ ENNReal.ofReal C *
      (forceSize (exterior K a) F + ENNReal.ofReal l) ∧
    (forceSize (exterior K a) F = 0 → flowSize (exterior K a) v ≤ ENNReal.ofReal e) := by
  have point (t : ℝ) : sizeX (exterior K a) (v t) ≤
      ENNReal.ofReal C * (forceSize (exterior K a) F + ENNReal.ofReal l) ∧
      (forceSize (exterior K a) F = 0 → sizeX (exterior K a) (v t) ≤ ENNReal.ofReal e) := by
    let k := max 0 t + 1
    have hk : 0 < k := (le_max_left 0 t).trans_lt (lt_add_one _)
    have ht : t ∈ Iio k := (le_max_right 0 t).trans_lt (lt_add_one _)
    have hx : sizeX (exterior K a) (v t) ≤ (part a h hh l F v k).X K :=
      le_biSup (fun t => sizeX (exterior K a) (v t)) ht
    obtain ⟨h1,h2⟩ := hb _ (part_solution hr hm ha hh hl hF hz hv hk) rfl
    have hZ := part_Z K a h hh l F v k
    exact ⟨hx.trans (h1.trans (mul_le_mul_right (add_le_add hZ le_rfl) _)),
      fun he => hx.trans (h2 (nonpos_iff_eq_zero.mp (hZ.trans he.le)))⟩
  exact ⟨iSup_le fun t => (point t).1, fun he => iSup_le fun t => (point t).2 he⟩

end Finn.RestEnergy
