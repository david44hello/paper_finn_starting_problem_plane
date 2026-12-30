-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FiniteCommon
public import Finn.FiniteExistence
public import Finn.FiniteCoercive
public import Finn.FiniteWeak
public import Finn.FiniteBound
public import Finn.FiniteSlice
public import Finn.FiniteGlue

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.FiniteSolver


open scoped ContDiff
open Finn.Finite EnergyTest
variable {Ω : Set Plane} {k : ℝ} {h : Speed} {φ ψ u b c e : Flow} {F G : Stress}

private theorem recover {w : Flow} (hr : Raw Ω k h b F u G)
    (hw : Admissible Ω k w G)
    (he : ∀ᵐ s ∂volume.restrict (Ioo 0 k), w s =ᵐ[dx Ω] u s) :
    Forced Ω k h w b F := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hu := hr.vel.aestronglyMeasurable
  have hm := hw.meas
  have he' : Function.uncurry u =ᵐ[cylinder Ω k] Function.uncurry w := by
    refine hu.ae_eq_mk.trans (EventuallyEq.trans ?_ hm.ae_eq_mk.symm)
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      hu.stronglyMeasurable_mk.measurable hm.stronglyMeasurable_mk.measurable)).mpr ?_
    filter_upwards [he,Measure.ae_ae_of_ae_prod hu.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with s hs h₁ h₂
    filter_upwards [h₁,h₂,hs] with y hy hu' hw'
    exact hy.symm.trans (hw'.symm.trans hu')
  intro φ hφ
  obtain ⟨hi,hz⟩ := hr.weak φ
    ⟨hφ.1,hφ.2.1,hφ.2.2.1.trans (prod_mono Ioo_subset_Iio_self Subset.rfl),hφ.2.2.2⟩
  have hd : density h u b F φ =ᵐ[cylinder Ω k] density h w b F φ := by
    filter_upwards [he'] with p hp
    change u p.1 p.2 = w p.1 p.2 at hp
    rw [density,density,hp]
  have hsup : Function.support (density h w b F φ) ⊆ Ioo 0 k ×ˢ univ := by
    rintro ⟨s,y⟩ hp
    refine ⟨?_,mem_univ _⟩
    by_contra hn
    have ha := MildWeak.smooth_of_test hφ
    have h0 : φ s = 0 := ha.probe.zero hn
    have ht : deriv (fun r => φ r y) s = 0 := congrFun (ha.time.probe.zero hn) y
    apply hp
    have hdz (i : Fin 2) : Dx i (0 : Field) = 0 := by ext; simp [Dx]
    simp [density,ht,h0,hdz,lap,pair,grad]
  have hi' := hi.congr hd
  have hz' := (integral_congr_ae hd.symm).trans hz
  rw [EnergyTest.cylinder,Measure.restrict_prod_eq_prod_univ] at hi' hz'
  exact ⟨(integrableOn_iff_integrable_of_support_subset hsup).mp hi',
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp hsup)).symm.trans hz'⟩

/-- The solution starts at rest. Its two forcing terms need be square
integrable only on the chosen finite cylinder. -/
theorem interval (ho : IsOpen Ω) (hg : EnergyVariational.GraphDensity Ω)
    (hd : DualMild.Density Ω) (hk : 0 < k) (hh : MeasurableSpeed h)
    (hb : MemLp (Function.uncurry b) 2 (cylinder Ω k))
    (hf : MemLp (Function.uncurry F) 2 (cylinder Ω k)) :
    ∃ w G, w 0 = 0 ∧ Admissible Ω k w G ∧ Forced Ω k h w b F := by
  obtain ⟨x,hx⟩ := FiniteExistence.exists_riesz (Ω := Ω) hk hh
    (fun _ hφ => FiniteCoercive.bound ho hk hh hφ) b F
  obtain ⟨u,G,hr⟩ := FiniteDecode.raw ho hk hh hb hf hx
  have hS := FiniteSlice.slices ho hk hh hb hf hr
  have hc := FiniteCommon.common hg hS
  have hB := FiniteBound.bounded ho hk hS hc
  obtain ⟨w,h₀,hw,he⟩ := FiniteWeak.rep ho hk hd hS hc hB
  exact ⟨w,G,h₀,hw,recover hr hw he⟩

/-- Linear variational existence for every measurable drift in [0,1],
every admissible scale and all locally L² body and stress loads. -/
theorem solver {K : Set Plane} (hK : Body K) : LiftMild.Solver K := by
  apply FiniteGlue.solver hK
  intro a ha k hk h hh b F Ω hb hf
  have ho : IsOpen Ω :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl
  exact interval ho (GraphApprox.density hK ha.1) (GraphApprox.velocity hK ha.1) hk hh hb hf

end Finn.FiniteSolver
