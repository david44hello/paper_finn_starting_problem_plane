-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.RepresentationLimit
public import Finn.FarSourceLinear
public import Finn.Biot

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Representation
open Vorticity FarSource

/-! The finite-time Duhamel input for Lemma 5. The earlier-time term
contains the cut velocity minus the localized inverse curl. -/

def corrected (P : Trajectory) (ζ ρ : Scalar) (ψ : ℝ → Scalar) (s : ℝ) : Field :=
  cutVelocity ζ P.v ψ s - biot (q' ζ ρ P.v ψ s)

def earlierHeat (P : Trajectory) (ζ ρ : Scalar) (ψ : ℝ → Scalar) (t r : ℝ) (y : Plane) :=
  Extension.heat (corrected P ζ ρ ψ (t-r)) r (y - (distance P.h t r, 0))

/-- Only finite lags are requested. The equation concerns the vector
velocity itself before taking any norms. The seven source integrals are
required only on the corresponding bounded time interval. -/
def FiniteFormula (K : Set Plane) (P : Trajectory) (ζ ρ : Scalar) (ψ : ℝ → Scalar)
    (B : Flow) (J : Kernels) : Prop :=
  ∀ t ∈ P.I, ∀ r : ℝ, 0 < r → ∀ᵐ y ∂dx far,
    Convolutions K P (coefficients ζ ρ P.h P.v P.F ψ B) J t y (Ioo 0 r)
      (P.v t y - earlierHeat P ζ ρ ψ t r y)

variable {K : Set Plane} {T : Evolution} {E : Field} {P : Trajectory}
  {J : Kernels} {C S : ℝ≥0∞} {ζ ρ : Scalar} {ψ : ℝ → Scalar} {B : Flow}
  {t : ℝ}

/-- The initial contribution tends to zero for every observation point.
Its defining Gaussian integral exists for every positive delay. -/
theorem earlierHeat_limit {L : ℝ≥0∞} (hL : L < ⊤)
    (hu : ∀ s < t, eLpNorm (corrected P ζ ρ ψ s) 4 volume ≤ L) (y : Plane) :
    Tendsto (fun r => earlierHeat P ζ ρ ψ t r y) atTop (𝓝 0) := by
  have hr : Tendsto (fun r : ℝ => r ^ (-1/4 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)
  have he := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hr) (.inr hL.ne)
  rw [ENNReal.ofReal_zero, zero_mul] at he
  apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
  have hb := hu _ (sub_lt_self t h)
  exact (heat_four (hb.trans_lt hL) h (y - (distance P.h t r, 0))).2.trans
    (mul_le_mul_right hb _)

theorem FiniteFormula.vector (hv : FiniteFormula K P ζ ρ ψ B J)
    (hK : Body K) (hp : P.Solution K T E) (hj : J.Bounds C)
    (hs : System P.I ζ ρ P.h P.v P.F ψ B 3 6 S) (hS : S < ⊤)
    (ha : ∀ t, P.annulus t < ⊤)
    (hu : ∀ t ∈ P.I, ∃ L : ℝ≥0∞, L < ⊤ ∧
      ∀ s < t, eLpNorm (corrected P ζ ρ ψ s) 4 volume ≤ L) :
    VectorFormula K P ζ ρ ψ B J := by
  intro t ht
  obtain ⟨L,hL,hfour⟩ := hu t ht
  have hn : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hfar : MeasurableSet far := measurableSet_le measurable_const continuous_radius.measurable
  filter_upwards [ae_restrict_mem hfar, ae_all_iff.mpr
    (fun k : ℕ => hv t ht (k+1) (by positivity))] with y hy h
  have hl := (earlierHeat_limit hL hfour y).comp hn
  have hlim : Tendsto (fun k : ℕ => P.v t y - earlierHeat P ζ ρ ψ t (k+1) y)
      atTop (𝓝 (P.v t y)) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x := P.v t y)).sub hl
  exact Convolutions.limit h hlim hj (total_lt_top hs hK hp ht hS (ha t) hy)

/-- The uniform L⁴ bound follows from the cut velocity and the
mean-zero Biot–Savart estimate on the very same corrected source. -/
theorem FiniteFormula.toVectorFormula (hv : FiniteFormula K P ζ ρ ψ B J)
    (hK : Body K) (hp : P.Solution K T E) (hj : J.Bounds C)
    (hs : LinearResult K T E P ζ ρ ψ B S) (hS : S < ⊤)
    (ha : ∀ t, P.annulus t < ⊤) :
    VectorFormula K P ζ ρ ψ B J := by
  refine hv.vector hK hp hj hs.toSystem hS ha ?_
  intro t ht
  have hL := hs.uniformFour t (ha t)
  have hM := ENNReal.mul_lt_top Biot.C4_lt (ENNReal.mul_lt_top hS (ha t))
  refine ⟨_, ENNReal.add_lt_top.mpr ⟨hL,hM⟩, ?_⟩
  intro s hst
  have hq := (hs.pastBounds t ht).velocity s hst.le
  refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ?_ (Biot.l4 hq.error hq.zero))
  exact le_biSup (fun r => eLpNorm (cutVelocity ζ P.v ψ r) 4 volume)
    (show s ∈ P.I ∩ Iic t from ⟨Tested.earlier hp.2.2.1 ht hst, hst.le⟩)

end Finn.Representation
