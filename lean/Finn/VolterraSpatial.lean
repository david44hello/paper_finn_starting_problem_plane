-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraSpace
public import Finn.EnergyTestHeat

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraBridge

open Window VolterraSpace

/-! Relating a velocity representative on the open fluid domain to the
two derivatives constructed by the Volterra equation. Only local spatial
regularity is used. No estimates at infinity or at the boundary enter
the identification of the derivatives. -/

variable {Ω K : Set Plane} {v w f g : Field} {q : ℝ}

theorem open_domain (hK : Body K) (a : ℝ) : IsOpen (exterior K a) :=
  (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl

theorem dx_cont (ho : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω) (i : Fin 2) :
    ContinuousOn (Dx i v) Ω :=
  (hv.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const

private theorem int_test (hv : ContinuousOn v Ω) (hg : SmoothTest Ω g) :
    Integrable (fun y => inner ℝ (v y) (g y)) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport g) ?_).mp
  · exact ((hv.mono hg.2.2).inner hg.1.continuous.continuousOn).integrableOn_compact hg.2.1
  · exact fun y hy => subset_tsupport g (show g y ≠ 0 from fun h => hy (by simp [h]))

theorem parts (ho : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω) (hg : SmoothTest Ω g)
    (i : Fin 2) : pairing Ω (Dx i v) g = -pairing Ω v (Dx i g) := by
  have hd := EnergyTest.smooth_dx hg i
  have he := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := v) (g := g) (v := axis i)
    (int_test (dx_cont ho hv i) hg) (int_test hv.continuousOn hd)
    (int_test hv.continuousOn hg)
    (fun x hx => (hv.differentiableOn one_ne_zero x (hg.2.2 hx)).differentiableAt
      (ho.mem_nhds (hg.2.2 hx))) (fun x _ => hg.1.differentiable (by simp) x)
  have ext (a b : Field) (hb : SmoothTest Ω b) :
      pairing Ω a b = ∫ y, inner ℝ (a y) (b y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport b from fun h => hy (hb.2.2 h))]
    exact inner_zero_right _
  rw [ext _ _ hg, ext _ _ hd]
  exact neg_eq_iff_eq_neg.mp he.symm

theorem congr_left (he : v =ᵐ[dx Ω] w) (g : Field) :
    pairing Ω v g = pairing Ω w g :=
  integral_congr_ae (he.mono fun _ h => by dsimp; rw [h])

private theorem int_test_smul {φ : Plane → ℝ} (hv : ContinuousOn v Ω)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun y => φ y • v y) (dx Ω) := by
  have : IsFiniteMeasureOnCompacts (dx Ω) := by unfold dx; infer_instance
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact (hφ.continuousOn.smul (hv.mono hs)).integrableOn_compact hc
  · exact fun y hy => subset_tsupport φ (show φ y ≠ 0 from fun h => hy (by simp [h]))

/-- The derivative given by all the compactly supported spatial tests
must be the actual derivative of a locally C¹ representative. -/
theorem identify (ho : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω) (hw : LocallyIntegrable w (dx Ω))
    (i : Fin 2) (h : ∀ g, SmoothTest Ω g → pairing Ω w g = -pairing Ω v (Dx i g)) :
    Dx i v =ᵐ[dx Ω] w := by
  have : IsFiniteMeasureOnCompacts (dx Ω) := by unfold dx; infer_instance
  have hd := dx_cont ho hv i
  have he : ∀ᵐ y ∂dx Ω, y ∈ Ω → (Dx i v - w) y = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hd.locallyIntegrableOn ho.measurableSet).sub (hw.locallyIntegrableOn _))
    intro φ hφ hc hs
    have hi := int_test_smul hd hφ.continuous hc hs
    have hj := hw.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub hi hj,sub_eq_zero]
    apply ext_inner_left ℝ
    intro c
    rw [← integral_inner hi, ← integral_inner hj]
    have ht : SmoothTest Ω (fun y => φ y • c) :=
      ⟨hφ.smul contDiff_const, hc.smul_right, (tsupport_smul_subset_left φ (fun _ => c)).trans hs⟩
    simpa only [pairing,inner_smul_right,real_inner_comm c] using
      (parts ho hv ht i).trans (h _ ht).symm
  filter_upwards [he, ae_restrict_mem ho.measurableSet] with y hy hm
  exact sub_eq_zero.mp (hy hm)

end Finn.VolterraBridge
