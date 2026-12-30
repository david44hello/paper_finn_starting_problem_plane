-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyTestEquation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

/-! Polarize the ordinary energy test. In forward time the backward
homogeneous solution has the extra stress −2∇v. This cancels exactly
the two mixed Dirichlet terms in the polarized identity. -/

variable {K Ω : Set Plane} {a r s : ℝ} {z v b : Flow} {F G H : Stress} {h : Speed}

theorem slices {E : Type} [NormedAddCommGroup E] {f : ℝ → Plane → E}
    (hf : MemLp (Function.uncurry f) 2 (cylinder Ω r)) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 r), MemLp (f u) 2 (dx Ω) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with u hm hu
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hu

theorem pair_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B : X → Tensor}
    (ha : MemLp A 2 μ) (hb : MemLp B 2 μ) :
    Integrable (fun p => pair (A p) (B p)) μ :=
  integrable_finsetSum _ fun i _ => inner_integrable (ha.eval i) (hb.eval i)

private theorem kinetic_real (hz : MemLp (z s) 2 (dx Ω)) :
    (kinetic Ω z s).toReal = pairing Ω (z s) (z s) := by
  rw [kinetic_eq hz, pairing]
  simp_rw [real_inner_self_eq_norm_sq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem kinetic_cross (hz : MemLp (z s) 2 (dx Ω)) (hv : MemLp (v s) 2 (dx Ω)) :
    (kinetic Ω z s).toReal + (kinetic Ω v s).toReal - (kinetic Ω (z-v) s).toReal =
      2 * pairing Ω (z s) (v s) := by
  rw [kinetic_real hz, kinetic_real hv, kinetic_real (z := z-v) (hz.sub hv)]
  unfold pairing
  have hd : MemLp ((z-v) s) 2 (dx Ω) := hz.sub hv
  rw [← integral_add' (inner_integrable hz hz) (inner_integrable hv hv),
    ← integral_sub' ((inner_integrable hz hz).add (inner_integrable hv hv))
      (inner_integrable hd hd), ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [Pi.sub_apply, Pi.add_apply, inner_sub_left, inner_sub_right,
    real_inner_comm (v s y) (z s y)]
  ring

private theorem rate_cross (x y b : Vec) (F G H : Tensor) :
    rate x b F G + rate y 0 (-(H+H)) H -
      rate (x-y) b (F - (-(H+H))) (G-H) =
    2 * (inner ℝ b y - pair F H) := by
  have hsq (A : Tensor) : matrixSize A ^ 2 = ∑ i, ‖A i‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [rate, hsq, pair, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, inner_zero_left,
    inner_sub_left, inner_sub_right, inner_neg_left, inner_add_left, norm_sub_sq_real,
    real_inner_comm (H 0) (G 0), real_inner_comm (H 1) (G 1), real_inner_self_eq_norm_sq]
  ring

private theorem forced_sub (hz : Forced Ω r h z b F) (hv : Forced Ω r h v 0 H) :
    Forced Ω r h (z-v) b (F-H) := by
  intro φ hφ
  obtain ⟨iz, ez⟩ := hz φ hφ
  obtain ⟨iv, ev⟩ := hv φ hφ
  have he : density h (z-v) b (F-H) φ = density h z b F φ - density h v 0 H φ := by
    funext p
    simp only [density, Pi.sub_apply, inner_sub_left, pair, Finset.sum_sub_distrib,
      Pi.zero_apply, inner_zero_left]
    ring
  rw [he]
  exact ⟨iz.sub iv, by rw [integral_sub' iz iv, ez, ev, sub_zero]⟩

def work (b v : Flow) (F H : Stress) (p : ℝ × Plane) : ℝ :=
  inner ℝ (b p.1 p.2) (v p.1 p.2) - pair (F p.1 p.2) (H p.1 p.2)

private def power (z b : Flow) (F G : Stress) (p : ℝ × Plane) : ℝ :=
  rate (z p.1 p.2) (b p.1 p.2) (F p.1 p.2) (G p.1 p.2)

private theorem cross_balance (hr : 0 < r) (hz : Admissible Ω r z G)
    (hv : Admissible Ω r v H) (ez : Balance Ω z b F G r)
    (ev : Balance Ω v 0 (-(H+H)) H r)
    (ed : Balance Ω (z-v) b (F - (-(H+H))) (G-H) r) :
    Integrable (work b v F H) (cylinder Ω r) ∧
    pairing Ω (z r) (v r) = pairing Ω (z 0) (v 0) +
      ∫ p, work b v F H p ∂cylinder Ω r := by
  have iz : Integrable (power z b F G) (cylinder Ω r) := ez.1
  have iv : Integrable (power v 0 (-(H+H)) H) (cylinder Ω r) := ev.1
  have idiff : Integrable (power (z-v) b (F - (-(H+H))) (G-H)) (cylinder Ω r) := ed.1
  have he : power z b F G + power v 0 (-(H+H)) H -
      power (z-v) b (F - (-(H+H))) (G-H) = fun p => 2 * work b v F H p :=
    funext fun p => rate_cross _ _ _ _ _ _
  have hi := (iz.add iv).sub idiff
  rw [he] at hi
  refine ⟨?_, ?_⟩
  · simpa only [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul] using
      (hi.const_mul (2:ℝ)⁻¹)
  · have h := congrArg (fun f => ∫ p, f p ∂cylinder Ω r) he
    dsimp only at h
    rw [integral_sub' (iz.add iv) idiff, integral_add' iz iv, integral_const_mul] at h
    have h0 := kinetic_cross (hz.mem (left_mem_Icc.mpr hr.le)) (hv.mem (left_mem_Icc.mpr hr.le))
    have h1 := kinetic_cross (hz.mem (right_mem_Icc.mpr hr.le)) (hv.mem (right_mem_Icc.mpr hr.le))
    rw [ez.2, ev.2, ed.2] at h1
    unfold power at h
    linarith only [h0, h1, h]

/-- Endpoint duality for one pair of fields on the energy interval.
In particular, the complete space-time work density is integrable. -/
theorem endpoint (ht : Testing K) (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hr : 0 < r)
    (hh : MeasurableSpeed h) (hz : Admissible (exterior K a) r z G)
    (hb : MemLp (Function.uncurry b) 2 (cylinder (exterior K a) r))
    (hf : MemLp (Function.uncurry F) 2 (cylinder (exterior K a) r))
    (ez : Forced (exterior K a) r h z b F)
    (hv : Admissible (exterior K a) r v H)
    (ev : Forced (exterior K a) r h v 0 (-(H+H))) :
    Integrable (work b v F H) (cylinder (exterior K a) r) ∧
    pairing (exterior K a) (z r) (v r) = pairing (exterior K a) (z 0) (v 0) +
      ∫ p, work b v F H p ∂cylinder (exterior K a) r := by
  have hd (u : ℝ) : |h u| ≤ 1 := by rw [abs_of_nonneg (hh.2 u).1]; exact (hh.2 u).2
  have test := ht a ha r hr h hh.1 hd
  have hm : MemLp (Function.uncurry (-(H+H))) 2 (cylinder (exterior K a) r) :=
    (hv.grad.add hv.grad).neg
  have hrr := right_mem_Icc.mpr hr.le
  exact cross_balance hr hz hv (test _ _ _ _ hz hb hf ez r hrr)
    (test _ _ _ _ hv MemLp.zero hm ev r hrr)
    (test _ _ (F - (-(H+H))) _ (hz.sub hv) hb (hf.sub hm) (forced_sub ez ev) r hrr)

end Finn.DualMild
