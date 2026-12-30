-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SlowEquation
public import Finn.SlowGeometry
public import Finn.Cluster

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.SteadyScaling

open scoped ContDiff
open SlowEquation

/-- The stationary problem on the fixed obstacle, in the frame in which the
boundary data are zero and the fluid at infinity has speed a. -/
def Physical (K : Set Plane) (a : ℝ) (V : Field) : Prop :=
  ContDiffOn ℝ ∞ V Kᶜ ∧ ContinuousOn V (closure Kᶜ) ∧
    (∀ x ∈ frontier Kᶜ, V x = 0) ∧
    Tendsto V (comap radius atTop) (𝓝 (a • e₁)) ∧ MemLp (grad V) 2 (dx Kᶜ) ∧
    ∃ π : Plane → ℝ, ContDiffOn ℝ ∞ π Kᶜ ∧ ∀ x ∈ Kᶜ, divV V x = 0 ∧
      ∀ i, -lap V x i + (∑ j, Dx j (fun y => tensor V V y j) x i) + Dx i π x = 0

/-- The fixed-domain small-speed uniqueness input (Korobkov–Ren). -/
def Uniqueness (K : Set Plane) : Prop :=
  ∃ r > (0:ℝ), ∀ a ∈ Ioc 0 r, ∀ V W, Physical K a V → Physical K a W →
    EqOn W V Kᶜ

theorem physical {K : Set Plane} (hK : Body K) {a : ℝ} (ha : 0 < a) {U : Field}
    (hU : Steady (exterior K a) U) : Physical K a (velocity a U) := by
  have hd : ContDiff ℝ ∞ (fun x : Plane => a • x) := by fun_prop
  obtain ⟨hi,hc,hb⟩ := SlowGeometry.boundary_scale (K := K) ha
  have ho : IsOpen (exterior K a) := (hK.2.2.1.image hd.continuous).isClosed.isOpen_compl
  obtain ⟨π,hπ,heq⟩ := hU.2.2.2.2.2
  refine ⟨?_,?_,?_,SlowGeometry.limit_scale ha hU.2.2.2.1,SlowGeometry.gradient_scale hK ha hU,
    (fun x => a^2 * π (a • x)),?_,?_⟩
  · have ha' : ContDiffOn ℝ ∞ (fun _ : Plane => a) Kᶜ := contDiffOn_const
    have he' : ContDiffOn ℝ ∞ (fun _ : Plane => e₁) Kᶜ := contDiffOn_const
    exact ha'.smul (he'.add (hU.1.comp hd.contDiffOn hi))
  · have ha' : ContinuousOn (fun _ : Plane => a) (closure Kᶜ) := continuousOn_const
    have he' : ContinuousOn (fun _ : Plane => e₁) (closure Kᶜ) := continuousOn_const
    exact ha'.smul (he'.add (hU.2.1.comp hd.continuous.continuousOn hc))
  · intro x hx
    rw [velocity,hU.2.2.1 _ (hb x hx),add_neg_cancel,smul_zero]
  · exact contDiffOn_const.mul (hπ.comp hd.contDiffOn hi)
  · intro x hx
    have hax := hi x hx
    exact rescaled_equation ha x (hU.1.contDiffAt (ho.mem_nhds hax))
      (hπ.contDiffAt (ho.mem_nhds hax)) (heq _ hax).1 (heq _ hax).2

theorem uniqueness {K : Set Plane} (hK : Body K) (hkr : Uniqueness K) : KorobkovRen K := by
  obtain ⟨r,hr,h⟩ := hkr
  refine ⟨r,hr,?_⟩
  intro a ha U V hu hv
  have he := h a ha _ _ (physical hK ha.1 hu) (physical hK ha.1 hv)
  have hm : MeasurableSet (exterior K a) :=
    (hK.2.2.1.image (show Continuous (fun x : Plane => a • x) by fun_prop)).measurableSet.compl
  filter_upwards [ae_restrict_mem (μ := volume) hm] with y hy
  have hx : a⁻¹ • y ∈ Kᶜ :=
    fun hmem => hy ⟨_, hmem, smul_inv_smul₀ ha.1.ne' y⟩
  have heq := congrArg (fun z : Vec => a⁻¹ • z) (he hx)
  simpa only [velocity, inv_smul_smul₀ ha.1.ne', smul_inv_smul₀ ha.1.ne', add_right_inj] using heq

end Finn.SteadyScaling
