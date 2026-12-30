-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteCore
public import Finn.AnnulusBuildStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteRates


open scoped ContDiff
open Finn.Finite EnergyTest
variable {Ω : Set Plane} {k : ℝ} {h : Speed} {φ ψ u b c e : Flow} {F G : Stress}

abbrev L (Ω : Set Plane) := Lp Vec 2 (dx Ω)
abbrev X (Ω : Set Plane) := L Ω × L Ω × L Ω

variable {v : Field} {D : Force} {t : ℝ}

def coordinates (Ω : Set Plane) (v : Field) (D : Force) : X Ω :=
  (AnnulusBuild.two Ω v, AnnulusBuild.two Ω (fun y => D y 0),
    AnnulusBuild.two Ω (fun y => D y 1))

/-- Continuity with respect to the spatial L² argument. The time
integral uses the same spatial vector as test on every slice. -/
def work (Ω : Set Plane) (b : Flow) (t : ℝ) (v : L Ω) :=
  ∫ r in Ioo 0 t, pairing Ω (b r) v

local instance : SFinite (dx Ω) := by unfold dx; infer_instance

theorem work_eq (hb : MemLp (Function.uncurry b) 2 (cylinder Ω t)) (v : L Ω) :
    work Ω b t v = inner ℝ (hb.toLp _) (((Lp.memLp v).comp_snd
      (volume.restrict (Ioo (0:ℝ) t))).toLp _) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [work,L2.inner_def]
  have hw := (Lp.memLp v).comp_snd (volume.restrict (Ioo (0:ℝ) t))
  refine (integral_prod _ (inner_integrable hb hw)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hb.coeFn_toLp,hw.coeFn_toLp] with p hp hq
  rw [hp,hq]

theorem continuous_work (hb : MemLp (Function.uncurry b) 2 (cylinder Ω t)) :
    Continuous (work Ω b t) := by
  let μ := volume.restrict (Ioo (0:ℝ) t)
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let f (v : L Ω) := ((Lp.memLp v).comp_snd μ).toLp _
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rw [ContinuousAt,tendsto_iff_edist_tendsto_0]
    have h := ((continuous_id.edist (continuous_const (y := x))).tendsto x)
    simp only [id_eq,edist_self] at h
    have hf := ENNReal.Tendsto.const_mul (a := μ univ ^ (1/(2:ℝ≥0∞)).toReal)
      h (Or.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (measure_ne_top _ _)))
    rw [mul_zero] at hf
    refine hf.congr fun y => ?_
    rw [Lp.edist_def y x]
    unfold f
    rw [Lp.edist_toLp_toLp]
    have hm : AEStronglyMeasurable (⇑y - ⇑x) (Measure.map Prod.snd (μ.prod (dx Ω))) := by
      rw [Measure.map_snd_prod]
      exact ((Lp.memLp y).sub (Lp.memLp x)).aestronglyMeasurable.smul_measure _
    change _ = eLpNorm ((⇑y - ⇑x) ∘ Prod.snd) 2 (μ.prod (dx Ω))
    rw [← eLpNorm_map_measure hm measurable_snd.aemeasurable,Measure.map_snd_prod,
      eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by finiteness)]
    rfl
  rw [show work Ω b t = fun v => inner ℝ (hb.toLp _) (f v) from funext (work_eq hb)]
  exact continuous_const.inner (𝕜 := ℝ) hc

theorem work_two (hv : MemLp v 2 (dx Ω)) (b : Flow) (t : ℝ) :
    work Ω b t (AnnulusBuild.two Ω v) = ∫ r in Ioo 0 t, pairing Ω (b r) v := by
  rw [work,AnnulusBuild.two,dite_eq_left hv]
  exact integral_congr_ae (ae_of_all _ fun _ => DualMild.pairing_congr
    EventuallyEq.rfl hv.coeFn_toLp)

theorem pairing_int (hb : MemLp (Function.uncurry b) 2 (cylinder Ω t))
    (hv : MemLp v 2 (dx Ω)) :
    Integrable (fun r => pairing Ω (b r) v) (volume.restrict (Ioo 0 t)) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  exact (inner_integrable hb (hv.comp_snd _)).integral_prod_left

def agrees (Ω : Set Plane) (u b c e : Flow) (t : ℝ) : Set (X Ω) :=
  {x | inner ℝ (AnnulusBuild.two Ω (u t)) x.1 =
    work Ω b t x.1 + work Ω c t x.2.1 + work Ω e t x.2.2}

theorem agrees_iff (hu : MemLp (u t) 2 (dx Ω))
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω t))
    (hc : MemLp (Function.uncurry c) 2 (cylinder Ω t))
    (he : MemLp (Function.uncurry e) 2 (cylinder Ω t))
    (hv : MemLp v 2 (dx Ω)) (hd : ∀ i, MemLp (fun y => D y i) 2 (dx Ω)) :
    coordinates Ω v D ∈ agrees Ω u b c e t ↔
      pairing Ω (u t) v = ∫ s in Ioo 0 t, rates Ω b c e v D s := by
  simp only [coordinates,agrees,mem_ofPred_eq,AnnulusBuild.two_inner hu hv,work_two hv,
    work_two (hd _)]
  have ha := pairing_int hb hv
  have h₀ := pairing_int hc (hd 0)
  have h₁ := pairing_int he (hd 1)
  rw [← integral_add' ha h₀, ← integral_add' (ha.add h₀) h₁]
  rfl

end Finn.FiniteRates
