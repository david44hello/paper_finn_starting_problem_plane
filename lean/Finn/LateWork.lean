-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RestartNormTranslate
public import Finn.DualMildClock
public import Finn.EnergyVariational
public import Finn.SmoothingSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.LateWork

open EnergyTest
variable {Ω K : Set Plane} {b E v : Field} {a t : ℝ} {h : Speed} {u : Flow}

private def cost (b v E : Field) (y : Plane) :=
  2 * ‖inner ℝ (b y) ((v+E) y)‖ₑ + ‖v y‖ₑ ^ 4

private theorem work (b v E : Field) (G : Force) (y : Plane) :
    ENNReal.ofReal (rate ((v+E) y) (b y) ((-tensor v v) y) (G y) + matrixSize (G y)^2) ≤
      cost b v E y := by
  have hsize : matrixSize ((-tensor v v) y) = ‖v y‖ * ‖v y‖ := by
    rw [← matrixSize_tensor]
    simp [matrixSize]
  have hp := young_pair ((-tensor v v) y) (G y)
  rw [hsize] at hp
  unfold cost rate
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← show ENNReal.ofReal (2 * ‖inner ℝ (b y) ((v+E) y)‖) =
      2 * ENNReal.ofReal ‖inner ℝ (b y) ((v+E) y)‖ by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.norm_eq_abs]
  linarith only [hp,le_abs_self (inner ℝ (b y) ((v+E) y))]

private theorem spatial (hb : MemLp b (4/3) (dx Ω)) (hv : MemLp v 4 (dx Ω))
    (he : MemLp E 4 (dx Ω)) :
    (∫⁻ y, cost b v E y ∂dx Ω) ≤
      2 * (eLpNorm b (4/3) (dx Ω) * (eLpNorm v 4 (dx Ω) + eLpNorm E 4 (dx Ω))) +
        eLpNorm v 4 (dx Ω) ^ 4 := by
  have hm := hb.aestronglyMeasurable.inner (𝕜 := ℝ) (hv.add he).aestronglyMeasurable
  unfold cost
  have h' : AEMeasurable (fun y => 2 * ‖inner ℝ (b y) ((v+E) y)‖ₑ) (dx Ω) :=
    aemeasurable_const.mul hm.eNorm
  rw [lintegral_add_left' h',
    lintegral_const_mul' _ _ (by finiteness), EnergyUnique.norm_four_pow hv.aestronglyMeasurable]
  refine add_le_add (mul_le_mul_right (lintegral_eNorm_le_eLpNorm_one.trans ?_) _) le_rfl
  have hh : ENNReal.HolderTriple (4/3) 4 1 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
    (f := b) (g := v+E) (μ := dx Ω) (p := 4/3) (q := 4)
    (inner ℝ) 1 (continuous_fst.inner continuous_snd)
    (ae_of_all _ fun _ => by simpa using norm_inner_le_norm (𝕜 := ℝ) _ _)
    (zero_lt_one : (0 : ℝ≥0∞) < 1)
  exact (show eLpNorm (fun y => inner ℝ (b y) ((v+E) y)) 1 (dx Ω) ≤
    eLpNorm b (4/3) (dx Ω) * eLpNorm (v+E) 4 (dx Ω) by simpa using h).trans
      (mul_le_mul_right (eLpNorm_add_le (by norm_num)) _)

def load (Ω : Set Plane) (E : Field) (M : ℝ≥0∞) : ℝ≥0∞ :=
  2 * (eLpNorm (Dx 0 E - lap E) (4/3) (dx Ω) * (4*M + eLpNorm E 4 (dx Ω))) + (4*M)^4

theorem load_lt (Ω : Set Plane) (hE : Lift E) {M : ℝ≥0∞} (hM : M < ⊤) : load Ω E M < ⊤ := by
  have hb : MemLp (Dx 0 E - lap E) (4/3) (dx Ω) :=
    ((Tested.dx_memLp hE).sub (Tested.lap_memLp hE)).restrict _
  have he : MemLp E 4 (dx Ω) := (Tested.lift_memLp hE).restrict _
  have h₁ := hb.eLpNorm_lt_top
  have h₂ := he.eLpNorm_lt_top
  unfold load
  finiteness

private theorem spatial_bound (hE : Lift E) (hv : AEStronglyMeasurable v (dx Ω)) {M : ℝ≥0∞}
    (hm : sizeX Ω v ≤ M) (hM : M < ⊤) :
    (∫⁻ y, cost (Dx 0 E - lap E) v E y ∂dx Ω) ≤ load Ω E M := by
  have hb : MemLp (Dx 0 E - lap E) (4/3) (dx Ω) :=
    ((Tested.dx_memLp hE).sub (Tested.lap_memLp hE)).restrict _
  have he : MemLp E 4 (dx Ω) := (Tested.lift_memLp hE).restrict _
  have hd := (Smoothing.four_le_sizeX hv).trans (mul_le_mul_right hm 4)
  have hw : MemLp v 4 (dx Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (4:ℝ≥0∞) ≠ 0)).mpr
      (hd.trans_lt (ENNReal.mul_lt_top (by finiteness) hM))
  refine (spatial hb hw he).trans ?_
  unfold load
  gcongr


private theorem after_one (test : Testing K) (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hu : WeakSolution (exterior K a) E h 0 u)
    (ht : 1 < t) :
    let Ω := exterior K a
    let z := fun r => u (r+1) + h (r+1) • E
    ∃ G, Admissible Ω (t-1) z G ∧ Balance Ω z (fun _ => Dx 0 E - lap E)
      (fun r => negativeProduct u u (r+1)) G (t-1) := by
  intro Ω z
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h₀ := zero_lt_one.trans ht
  obtain ⟨D,hD⟩ := RestartNorm.lift_admissible hE hh hu h₀
  let G := fun r => D (r+1)
  have had : Admissible Ω (t-1) z G := DualMild.translate_admissible zero_le_one hD
  have hF := DualMild.translate_mem (f := negativeProduct u u) zero_le_one
    (RestartNorm.stress_two (Tested.measurable_exterior hK a) hE hh hu h₀)
  have hb : MemLp (Dx 0 E - lap E) 2 (dx Ω) :=
    ((Tested.dx_memLp hE).sub (Tested.lap_memLp hE)).restrict _
  have he : DualMild.OnInterval Ω 1 t unitDrive (fun s => u s + h s • E)
      (fun _ => Dx 0 E - lap E) (negativeProduct u u) :=
    RestartNorm.lifted_forcing hE hh hu le_rfl ht
  have hs : t-1 ∈ Icc 0 (t-1) := ⟨(sub_pos.mpr ht).le,le_rfl⟩
  refine ⟨G,had,?_⟩
  have hh' := DualMild.translate_forced he
  have hm : Measurable (fun r : ℝ => unitDrive (r+1)) := measurable_const
  exact test a ha (t-1) (sub_pos.mpr ht) (fun r => unitDrive (r+1)) hm
    (fun _ => by change |(1:ℝ)| ≤ 1; norm_num) z (fun _ => Dx 0 E - lap E)
    (fun r => negativeProduct u u (r+1)) G had
    (hb.comp_snd (volume.restrict (Ioo 0 (t-1)))) hF hh' (t-1) hs

private theorem averaged {G : Stress} (ht : 0 < t)
    (had : Admissible Ω t (fun r => u (r+1) + h (r+1) • E) G)
    (H : Balance Ω (fun r => u (r+1) + h (r+1) • E) (fun _ => Dx 0 E - lap E)
      (fun r => negativeProduct u u (r+1)) G t) :
    (∫⁻ r in Ioo 0 t, Poincare.dirichlet Ω (G r)) ≤
      kinetic Ω (fun r => u (r+1) + h (r+1) • E) 0 +
        ∫⁻ r in Ioo 0 t, ∫⁻ y, cost (Dx 0 E - lap E) (u (r+1)) (h (r+1) • E) y ∂dx Ω := by
  have H' := tested_bound had (s := t) ⟨ht.le,le_rfl⟩ H (c := 0) ENNReal.zero_ne_top
    (fun r => cost (Dx 0 E - lap E) (u (r+1)) (h (r+1) • E)) (by
      intro r y
      rw [zero_mul,zero_add]
      exact work (Dx 0 E - lap E) (u (r+1)) (h (r+1) • E) (G r) y)
  rw [zero_mul,zero_mul,zero_add] at H'
  exact le_add_self.trans H'

/-- After time one the lift is constant. The force work is bounded
by an L⁴ estimate and a finite cost for this lift on each unit of time. -/
theorem balance (test : Testing K) (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hE : Lift E) (hh : Start h) (hu : WeakSolution (exterior K a) E h 0 u)
    (hm : flowSize (exterior K a) u < ⊤) (ht : 1 < t) :
    let Ω := exterior K a
    let z := fun r => u (r+1) + h (r+1) • E
    ∃ G, Admissible Ω (t-1) z G ∧
      (∫⁻ r in Ioo 0 (t-1), Poincare.dirichlet Ω (G r)) ≤
        kinetic Ω z 0 + load Ω E (flowSize Ω u) * ENNReal.ofReal (t-1) := by
  intro Ω z
  obtain ⟨G,had,H⟩ := after_one test hK ha hE hh hu ht
  refine ⟨G,had,(averaged (u := u) (h := h) (E := E) (sub_pos.mpr ht) had H).trans
    (add_le_add le_rfl ?_)⟩
  have heq : load Ω E (flowSize Ω u) * ENNReal.ofReal (t-1) =
      ∫⁻ _r in Ioo (0:ℝ) (t-1), load Ω E (flowSize Ω u) := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
  rw [heq]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr₁ : 1 ≤ r+1 := le_add_of_nonneg_left hr.1.le
  rw [hh.2.2.2 _ hr₁,one_smul]
  exact spatial_bound hE (hu.1.1 _ (zero_le_one.trans hr₁)).aestronglyMeasurable
    (Rigidity.sizeX_le_flowSize _ u _) hm

end Finn.LateWork
