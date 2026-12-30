-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.EnergyVectorIntegrable

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.EnergyVector
open Vorticity FarSource Extension
open Finn.Representation (Kernels biot rotInv)

/-! Measurable representatives of the two localized fields. Only the
coefficients entering these fields need joint measurability. In particular,
this construction leaves the choice of the initial field to the caller. -/

variable {K : Set Plane} {P : EnergyData} {q : Pieces} {ζ ρ : Scalar} {ψ : ℝ → Scalar}
  {B : Flow} {c : Coefficients} {J : Kernels} {S A : ℝ≥0∞} {T t : ℝ}
  {h : Speed} {b b' : ℝ → Scalar} {k : Flow}

theorem measurable_biot (hb : Measurable (Function.uncurry b)) :
    Measurable (Function.uncurry fun t => biot (b t)) := by
  have hm : Measurable fun p : (ℝ × Plane) × Plane =>
      b p.1.1 p.2 • rotInv (p.1.2 - p.2) :=
    (hb.comp (measurable_fst.fst.prodMk measurable_snd)).smul
      (Biot.measurable_rotInv.comp (measurable_fst.snd.sub measurable_snd))
  exact (measurable_const (a := (2 * Real.pi)⁻¹)).smul
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_convolution (hh : Start h) (hb : Measurable (Function.uncurry b))
    (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (convolution h b k)) := by
  have hm : Measurable fun p : ((ℝ × Plane) × ℝ) × Plane =>
      integrand h b k p.1.1.1 p.1.1.2 p.1.2 p.2 :=
    (hb.comp ((measurable_fst.fst.fst.sub measurable_fst.snd).prodMk measurable_snd)).smul
      (measurable_shifted hh hk)
  change Measurable (fun p : ℝ × Plane => convolution h b k p.1 p.2)
  simp only [convolution, ← integral_indicator measurableSet_Ioo]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have hi : MeasurableSet {p : (ℝ × Plane) × ℝ | p.2 ∈ Ioo 0 p.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.fst)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).indicator hi

theorem measurable_annularFlow (hh : Start h)
    (h₁ : ∀ i, Measurable (Function.uncurry (c.first i)))
    (h₂ : ∀ i j, Measurable (Function.uncurry (c.second i j)))
    (hm₁ : ∀ i, Measurable (Function.uncurry (J.first i)))
    (hm₂ : ∀ i j, Measurable (Function.uncurry (J.second i j))) :
    Measurable (Function.uncurry (annularFlow h c J)) := by
  unfold Function.uncurry annularFlow
  exact (Finset.measurable_sum _ fun i _ => measurable_convolution hh (h₁ i) (hm₁ i)).add
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      measurable_convolution hh (h₂ i j) (hm₂ i j))

/-- Replacing a source on a product-null set preserves the whole field at
each observation time, since the lag is reflected about that time. -/
theorem convolution_congr (ht : t ≤ T)
    (hb : Function.uncurry b =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry b') :
    convolution h b k t = convolution h b' k t := by
  funext y
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod ((delayMap ht).ae hb)] with τ hτ
  refine integral_congr_ae ?_
  filter_upwards [hτ] with z hz
  change b (t-τ) z = b' (t-τ) z at hz
  rw [integrand, integrand, hz]

private def rep (hb : Joint (Ioo 0 T) b) : ℝ → Scalar :=
  Function.curry (hb.mk (Function.uncurry b))

/-- A measurable realization on all of spacetime. The instantaneous piece
agrees for almost every t as a field on the entire plane. The lag integral
agrees for every t ≤ T as a field on the entire plane. -/
theorem representatives (ζ : Scalar) (initial : Field) (hh : Start h)
    (he : Joint (Ioo 0 T) c.error)
    (h₁ : ∀ i, Joint (Ioo 0 T) (c.first i))
    (h₂ : ∀ i j, Joint (Ioo 0 T) (c.second i j))
    (hm₁ : ∀ i, Measurable (Function.uncurry (J.first i)))
    (hm₂ : ∀ i j, Measurable (Function.uncurry (J.second i j))) :
    ∃ q : Pieces, q.ζ = ζ ∧ q.initial = initial ∧
      Measurable (Function.uncurry q.V₀) ∧ Measurable (Function.uncurry q.V₁) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), q.V₀ t = biot (c.error t)) ∧
      ∀ t ≤ T, q.V₁ t = annularFlow h c J t := by
  let d : Coefficients := { c with
    first := fun i => rep (h₁ i)
    second := fun i j => rep (h₂ i j) }
  let q : Pieces := ⟨ζ, initial, fun t => biot (rep he t), annularFlow h d J⟩
  refine ⟨q, rfl, rfl, measurable_biot (b := rep he) he.stronglyMeasurable_mk.measurable,
    measurable_annularFlow (c := d) hh (fun i => (h₁ i).stronglyMeasurable_mk.measurable)
      (fun i j => (h₂ i j).stronglyMeasurable_mk.measurable) hm₁ hm₂, ?_, ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod he.ae_eq_mk] with t ht
    exact (Biot.biot_congr (f := c.error t) (g := rep he t) ht).symm
  intro t ht
  have ha (i : Fin 2) : convolution h (d.first i) (J.first i) t =
      convolution h (c.first i) (J.first i) t :=
    convolution_congr ht (h₁ i).ae_eq_mk.symm
  have hd (i j : Fin 2) : convolution h (d.second i j) (J.second i j) t =
      convolution h (c.second i j) (J.second i j) t :=
    convolution_congr ht (h₂ i j).ae_eq_mk.symm
  funext y
  simp only [q, annularFlow, ha, hd]

/-- Once the coefficients and kernels are measurable, only the two vector
equalities need to be checked for given representatives. -/
theorem Formula.of_eq (hK : Body K) (hp : P.Valid K)
    (hs : System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 S) (hS : S < ⊤) (hj : J.Bounds A)
    (h₁ : ∀ i, Joint (Ioo 0 P.T) (b₁' ζ ρ P.h P.z P.f ψ B i))
    (h₂ : ∀ i j, Joint (Ioo 0 P.T) (b₂' ζ ρ P.z ψ i j))
    (hm₁ : ∀ i, Measurable (Function.uncurry (J.first i)))
    (hm₂ : ∀ i j, Measurable (Function.uncurry (J.second i j)))
    (hv : ∀ᵐ t ∂volume.restrict (Ioo 0 P.T), ∀ᵐ y ∂dx far,
      q.V₀ t y = biot (q' ζ ρ P.z ψ t) y ∧
      q.V₁ t y = annularFlow P.h (coefficients ζ ρ P.h P.z P.f ψ B) J t y) :
    Formula P q ζ ρ ψ B J := by
  filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t he ht
  filter_upwards [he, ae_restrict_mem Biot.far_meas] with y hy hyf
  refine ⟨hy.1, ?_⟩
  rw [hy.2]
  exact convolutions hp (hs.energy hK hp) hS hj h₁ h₂ hm₁ hm₂ ht hyf

/-- Realize both pieces with the given mask and initial field. The joint
measurability assumptions concern only the three corrected source arrays
and the two kernel arrays that enter V₀ and V₁. -/
theorem exists_pieces (initial : Field) (hK : Body K) (hp : P.Valid K)
    (hs : System (Ioo 0 P.T) ζ ρ P.h P.z P.f ψ B 2 2 S) (hS : S < ⊤) (hj : J.Bounds A)
    (he : Joint (Ioo 0 P.T) (q' ζ ρ P.z ψ))
    (h₁ : ∀ i, Joint (Ioo 0 P.T) (b₁' ζ ρ P.h P.z P.f ψ B i))
    (h₂ : ∀ i j, Joint (Ioo 0 P.T) (b₂' ζ ρ P.z ψ i j))
    (hm₁ : ∀ i, Measurable (Function.uncurry (J.first i)))
    (hm₂ : ∀ i j, Measurable (Function.uncurry (J.second i j))) :
    ∃ q : Pieces, q.ζ = ζ ∧ q.initial = initial ∧
      Measurable (Function.uncurry q.V₀) ∧ Measurable (Function.uncurry q.V₁) ∧
      Formula P q ζ ρ ψ B J := by
  obtain ⟨q, hz, hi, hm, hn, hv, hw⟩ := representatives
    (c := coefficients ζ ρ P.h P.z P.f ψ B) ζ initial hp.2.1 he h₁ h₂ hm₁ hm₂
  refine ⟨q, hz, hi, hm, hn, Formula.of_eq hK hp hs hS hj h₁ h₂ hm₁ hm₂ ?_⟩
  filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t h ht
  exact ae_of_all _ fun y => ⟨congrFun h y, congrFun (hw t ht.2.le) y⟩

end Finn.EnergyVector
