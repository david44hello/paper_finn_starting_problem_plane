-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.TraceScalar
public import Finn.TraceRep
public import Finn.SpaceTimeProof
public import Finn.GraphVelocity
public import Finn.LiftMildCore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.TraceEnergy

open EnergyTest

/-! Space-time estimate from an energy class specified only up to sets
of measure zero. Tests extending past the left endpoint impose the
initial condition without evaluating the input field at time zero. -/

def WeakData (Ω : Set Plane) (T : ℝ) (h : Speed) (f : Field) (F : Stress) (u : Flow) : Prop :=
  Datum Ω f ∧ MemLp (Function.uncurry F) 2 (cylinder Ω T) ∧
  MemLp (Function.uncurry u) 2 (cylinder Ω T) ∧
  (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ᵐ s ∂volume.restrict (Ioo 0 T), eLpNorm (u s) 2 (dx Ω) ≤ M) ∧
  (∃ G : Stress, MemLp (Function.uncurry G) 2 (cylinder Ω T) ∧
    ∀ᵐ s ∂volume.restrict (Ioo 0 T), ZeroTrace Ω (u s) (G s) ∧
      ∀ᵐ y ∂dx Ω, (∑ i, G s y i i) = 0) ∧
  TraceScalar.Initial Ω T h u F f

variable {Ω : Set Plane} {T : ℝ} {u w : Flow} {F : Stress} {f : Field} {h : Speed}

theorem momentum (hi : TraceScalar.Initial Ω T h u F f)
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), w t = u t) :
    Momentum Ω (Ioo 0 T) h w F := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  intro φ hφ
  obtain ⟨hi',hz⟩ := hi φ
    ⟨hφ.1,hφ.2.1,hφ.2.2.1.trans (prod_mono Ioo_subset_Iio_self Subset.rfl),hφ.2.2.2⟩
  have ha := MildWeak.smooth_of_test hφ
  let L : ℝ × Plane → ℝ := fun p => inner ℝ (w p.1 p.2) (deriv (fun t => φ t p.2) p.1 +
    h p.1 • Dx 0 (φ p.1) p.2 + lap (φ p.1) p.2) - pair (F p.1 p.2) (grad (φ p.1) p.2)
  have hd : density h u 0 F φ =ᵐ[cylinder Ω T] L := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
    change w p.1 = u p.1 at hp
    simp only [density,L,hp,Pi.zero_apply,inner_zero_left,add_zero]
  have hsup : Function.support L ⊆ Ioo 0 T ×ˢ univ := by
    rintro ⟨s,y⟩ hp
    refine ⟨?_,mem_univ _⟩
    by_contra hn
    have h0 : φ s = 0 := ha.probe.zero hn
    have ht : deriv (fun r => φ r y) s = 0 := congrFun (ha.time.probe.zero hn) y
    have hdz (i : Fin 2) : Dx i (0 : Field) = 0 := by ext; simp [Dx]
    apply hp
    simp [L,ht,h0,hdz,lap,pair,grad]
  have hh := hi'.congr hd
  have hz' := (integral_congr_ae hd.symm).trans hz
  rw [ha.probe.zero (show (0:ℝ) ∉ Ioo 0 T by simp)] at hz'
  simp only [pairing,Pi.zero_apply,inner_zero_right,integral_zero,neg_zero] at hz'
  rw [EnergyTest.cylinder,Measure.restrict_prod_eq_prod_univ] at hh hz'
  exact ⟨(integrableOn_iff_integrable_of_support_subset hsup).mp hh,
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp hsup)).symm.trans hz'⟩

theorem masses (he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), w t = u t) (Ω : Set Plane) :
    localMass Ω w T = localMass Ω u T ∧ wakeMass w T = wakeMass u T := by
  constructor
  · apply lintegral_congr_ae
    filter_upwards [he] with t ht
    rw [ht]
  · apply lintegral_congr_ae
    filter_upwards [he] with t ht
    rw [ht]

end Finn.TraceEnergy
