-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusInputs
public import Finn.FreeLiftContinuity
public import Finn.ShiftDrift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Annulus

open FreeLift

/-! Concentric open sets for the two interior estimates and the final
restriction. The time shift is anchored at the terminal slice. -/

def band (a b : ℝ) : Set Plane := {y | a < radius y ∧ radius y < b}
def outer (ρ : ℝ) := band (ρ/2) (5/2)
def middle (ρ : ℝ) := band (3*ρ/4) (9/4)
def innerBand (ρ : ℝ) := band (7*ρ/8) (17/8)

variable {a b c d ρ r t : ℝ} {K : Set Plane}

private theorem rad_cont : Continuous radius := by unfold radius; fun_prop

theorem open_band (a b : ℝ) : IsOpen (band a b) :=
  (isOpen_lt continuous_const rad_cont).inter (isOpen_lt rad_cont continuous_const)

theorem ann_meas (ρ : ℝ) : MeasurableSet (Compact.ann ρ) :=
  (isOpen_lt rad_cont continuous_const).measurableSet.inter
    (isClosed_le continuous_const rad_cont).measurableSet

theorem compact_strip {S : Set Plane} (h : ∀ y ∈ S, a ≤ radius y ∧ radius y ≤ b)
    (hl : c < a) (hu : b < d) : IsCompact (closure S) ∧ closure S ⊆ band c d := by
  have he : closure S ⊆ {y | a ≤ radius y} ∩ Finn.Geometry.closedDisk b :=
    closure_minimal (fun y hy => h y hy)
      ((isClosed_le continuous_const rad_cont).inter (isClosed_le rad_cont continuous_const))
  exact ⟨(Finn.Geometry.isCompact_closedDisk b).of_isClosed_subset isClosed_closure
    (he.trans inter_subset_right), fun y hy => ⟨hl.trans_le (he hy).1, lt_of_le_of_lt (he hy).2 hu⟩⟩

theorem nested (hρ : 0 < ρ) :
    (IsCompact (closure (middle ρ)) ∧ closure (middle ρ) ⊆ outer ρ) ∧
    (IsCompact (closure (innerBand ρ)) ∧ closure (innerBand ρ) ⊆ middle ρ) ∧
    (IsCompact (closure (Compact.ann ρ)) ∧ closure (Compact.ann ρ) ⊆ innerBand ρ) := by
  refine ⟨compact_strip (a := 3*ρ/4) (b := 9/4) (fun _ h => ⟨h.1.le,h.2.le⟩)
    (by linarith) (by norm_num), compact_strip (a := 7*ρ/8) (b := 17/8)
    (fun _ h => ⟨h.1.le,h.2.le⟩) (by linarith) (by norm_num), ?_⟩
  exact compact_strip (a := ρ) (b := 2)
    (fun y h => ⟨h.2,(show radius y < 2 from h.1).le⟩) (by linarith) (by norm_num)

theorem depth (hρ : ρ ∈ Ioc (0 : ℝ) 2) (t : ℝ) :
    Ioc (t-ρ/4) t ⊆ Ioc (t-1) t :=
  Ioc_subset_Ioc (by linarith [hρ.2]) le_rfl

theorem displacement_primitive {h : Speed} (hh : MeasurableSpeed h) (t r : ℝ) :
    displacement h t r = ShiftDrift.primitive h t - ShiftDrift.primitive h r :=
  (ShiftDrift.primitive_sub hh.1 hh.2 r t).symm

theorem displacement_le {h : Speed} (hh : MeasurableSpeed h) (hrt : r ≤ t) :
    |displacement h t r| ≤ t-r := by
  have hi := ShiftDrift.intervalIntegrable hh.1 hh.2 r t
  have hl : 0 ≤ displacement h t r := intervalIntegral.integral_nonneg hrt
    (fun x _ => (hh.2 x).1)
  rw [abs_of_nonneg hl]
  refine (intervalIntegral.integral_mono_on hrt hi
    (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => (hh.2 x).2)).trans_eq ?_
  simp

theorem radius_triangle (x y : Plane) : radius (x + y) ≤ radius x + radius y := by
  have he (z : Plane) : ‖Complex.equivRealProdCLM.symm z‖ = radius z := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [radius, sq]
    rfl
  rw [← he, ← he, ← he, map_add]
  exact norm_add_le _ _

theorem obstacle_radius (hK : Body K) (ha : 0 < a) {z : Plane} (hz : z ∉ exterior K a) :
    radius z < a := by
  obtain ⟨x,hx,rfl⟩ := not_not.mp hz
  have hr : radius (a • x) = a * radius x := by
    change Real.sqrt ((a * x.1)^2 + (a * x.2)^2) = a * radius x
    rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    rfl
  rw [hr]
  exact mul_lt_of_lt_one_right ha (hK.2.1 hx)

/-- In moving coordinates every obstacle point has distance at least
ρ/8 from the entire outer band throughout the short cylinder. -/
theorem clearance (hK : Body K) (ha : 0 < a) (haρ : a ≤ ρ/8)
    {h : Speed} (hh : MeasurableSpeed h) (hr : r ∈ Ioc (t-ρ/4) t)
    {y z : Plane} (hy : y ∈ outer ρ) (hz : z ∉ exterior K a) :
    ρ/8 < radius (y - (displacement h t r,0) - z) := by
  let p : Plane := (displacement h t r,0)
  have hp : radius p ≤ t-r := by
    simpa [p,radius,Real.sqrt_sq_eq_abs] using displacement_le hh hr.2
  have hb := radius_triangle (y-p-z) z
  rw [sub_add_cancel] at hb
  have hc := radius_triangle (y-p) p
  rw [sub_add_cancel] at hc
  change ρ/8 < radius (y-p-z)
  linarith only [hb,hc,hp,hr.1,hy.1,obstacle_radius hK ha hz,haρ]

theorem avoids (hK : Body K) (ha : 0 < a) (haρ : a ≤ ρ/8)
    {h : Speed} (hh : MeasurableSpeed h) (hr : r ∈ Ioc (t-ρ/4) t)
    {y : Plane} (hy : y ∈ outer ρ) :
    y - (displacement h t r,0) ∈ exterior K a := by
  by_contra hz
  have hc := clearance hK ha haρ hh hr hy hz
  rw [sub_self, show radius 0 = 0 by simp [radius]] at hc
  linarith

/-- Translation of the zero extension. -/
def moving (U : Flow) (h : Speed) (t : ℝ) : Flow :=
  fun r y => U r (y - (displacement h t r, 0))

theorem moving_end (U : Flow) (h : Speed) (t : ℝ) : moving U h t t = U t := by
  funext y
  simp [moving, displacement, show ((0,0) : Plane) = 0 from rfl]

theorem moving_four {U : Flow} (hu : MemLp (U r) 4 volume) (h : Speed) (t : ℝ) :
    MemLp (moving U h t r) 4 volume ∧
      eLpNorm (moving U h t r) 4 volume = eLpNorm (U r) 4 volume := by
  have hm := measurePreserving_add_right (volume : Measure Plane) (-(displacement h t r,0))
  unfold moving
  simp only [sub_eq_add_neg]
  exact ⟨hu.comp_measurePreserving hm, eLpNorm_comp_measurePreserving hu.aestronglyMeasurable hm⟩

end Finn.Annulus
