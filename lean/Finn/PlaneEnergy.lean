-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneEnergyBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneEnergy

open Vorticity FarSource Finn.Representation KernelSpace

/-! Test the whole-plane velocity of Lemma 9 against a spatial field.
The lag, source point and observation point share one exceptional set of
observation times, independent of the test. -/

variable {T t : ℝ} {h : Speed} {w : Flow} {c : Coefficients}

section Pairings

variable {α : Type} [MeasurableSpace α] {μ : Measure α}
  {v u u' : Field} {f f' : α → ℝ}

/-- Both sides of a spatial test are integrable before and after moving
the integration in the observation point to the inside. -/
structure Paired (μ : Measure α) (v u : Field) (f : α → ℝ) : Prop where
  left : Integrable (fun y => inner ℝ (u y) (v y))
  right : Integrable f μ
  eq : (∫ y, inner ℝ (u y) (v y)) = ∫ p, f p ∂μ

theorem Paired.add (hu : Paired μ v u f) (hu' : Paired μ v u' f') :
    Paired μ v (fun y => u y + u' y) (fun p => f p + f' p) := by
  refine ⟨?_, hu.right.add hu'.right, ?_⟩
  · simp only [inner_add_left]
    exact hu.left.add hu'.left
  simp only [inner_add_left]
  rw [integral_add hu.left hu'.left, hu.eq, hu'.eq, integral_add hu.right hu'.right]

theorem Paired.sum {a : Fin 2 → Field} {b : Fin 2 → α → ℝ} (ha : ∀ i, Paired μ v (a i) (b i)) :
    Paired μ v (fun y => ∑ i, a i y) (fun p => ∑ i, b i p) := by
  simp only [Fin.sum_univ_two]
  exact (ha 0).add (ha 1)

theorem Absolute.paired [SFinite μ] {F : Plane → α → Vec} (ha : Absolute μ F)
    (hv : MemLp v 2 volume) :
    Paired μ v (fun y => ∫ p, F y p ∂μ) (fun p => ∫ y, inner ℝ (F y p) (v y)) := by
  refine ⟨?_, (ha.test hv).integral_prod_right, ha.fubini hv⟩
  refine (ha.test hv).integral_prod_left.congr ?_
  filter_upwards [ha.ae_integrable] with y hy
  change (∫ p, inner ℝ (F y p) (v y) ∂μ) = inner ℝ (∫ p, F y p ∂μ) (v y)
  symm
  rw [real_inner_comm, ← integral_inner hy]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

theorem Duhamel.paired {I : Set ℝ} {F : Plane → ℝ → Field} (hd : Duhamel I F)
    (hv : MemLp v 2 volume) :
    Paired ((volume.restrict I).prod volume) v (fun y => ∫ s in I, ∫ z, F y s z)
      (fun p => ∫ y, inner ℝ (F y p.1 p.2) (v y)) := by
  have hp := hd.absolute.paired hv
  exact ⟨hp.left.congr (hd.value.mono fun y hy => congrArg (inner ℝ · (v y)) hy),
    hp.right, (hd.fubini hv).trans (integral_prod _ hp.right).symm⟩

end Pairings

def heatPair (h : Speed) (w : Flow) (t : ℝ) (v : Field) (z : Plane) : ℝ :=
  ∫ y, inner ℝ (gaussian h w t y z) (v y)

def sourcePair (h : Speed) (c : Coefficients) (t : ℝ) (v : Field) (τ : ℝ) (z : Plane) : ℝ :=
  (∫ y, inner ℝ (stress h c t y τ z) (v y)) +
  (∑ i, ∫ y, inner ℝ (EnergyVector.integrand h (c.first i) (Oseen.first i) t y τ z) (v y)) +
  (∑ i, ∑ j, ∫ y,
    inner ℝ (EnergyVector.integrand h (c.second i j) (Oseen.second i j) t y τ z) (v y))

variable {v : Field} {g : Scalar}

theorem Convergence.paired_source (hc : Convergence T h w c t) (hh : Start h)
    (hv : MemLp v 2 volume) :
    Paired (cylinder t) v (fun y =>
      KernelSpace.potential h Oseen.divergence (WholeEnergy.clipped T c.force) t y +
        EnergyVector.annularFlow h c Oseen.J t y) (Function.uncurry (sourcePair h c t v)) := by
  have h₁ := Paired.sum fun i => (hc.first i).paired hv
  have h₂ := Paired.sum fun i => Paired.sum fun j => (hc.second i j).paired hv
  have hf := hc.force.paired hv
  simp only [potential_eq hh hc.time.2.le, EnergyVector.annularFlow, ← add_assoc]
  exact (hf.add h₁).add h₂

theorem Convergence.paired_heat (hc : Convergence T h w c t) (hv : MemLp v 2 volume) :
    Paired volume v (Extension.propagated h (w 0) t) (heatPair h w t v) := by
  rw [funext (propagated_eq h w hc.time.1)]
  exact hc.initial.paired hv

/-- Combine the source and heat pairings. The placement of the sums agrees
with the order of the coefficients in the scalar curl equation. -/
theorem Convergence.pair_rhs (hc : Convergence T h w c t) (hh : Start h)
    (hv : MemLp v 2 volume) :
    Integrable (heatPair h w t v) ∧
    Integrable (Function.uncurry (sourcePair h c t v)) (cylinder t) ∧
    (∫ y, inner ℝ (rhs T h w c t y) (v y)) =
      (∫ z, heatPair h w t v z) + ∫ τ in Ioo 0 t, ∫ z, sourcePair h c t v τ z := by
  have ha := hc.paired_heat hv
  have hb := hc.paired_source hh hv
  refine ⟨ha.right, hb.right, ?_⟩
  have he (y : Plane) : rhs T h w c t y = Extension.propagated h (w 0) t y +
      (KernelSpace.potential h Oseen.divergence (WholeEnergy.clipped T c.force) t y +
        EnergyVector.annularFlow h c Oseen.J t y) := by
    rw [rhs, add_comm, add_assoc]
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext y
    rw [inner_add_left]
  rw [integral_add ha.left hb.left, ha.eq, hb.eq, integral_prod _ hb.right]
  rfl

theorem pair_rhs (hd : WholeEnergy.Data T h w c) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : Field, MemLp v 2 volume →
      Integrable (heatPair h w t v) ∧
      Integrable (Function.uncurry (sourcePair h c t v)) (cylinder t) ∧
      (∫ y, inner ℝ (rhs T h w c t y) (v y)) =
        (∫ z, heatPair h w t v z) + ∫ τ in Ioo 0 t, ∫ z, sourcePair h c t v τ z :=
  (convergence hd).mono fun _ hc _ hv => hc.pair_rhs hd.start hv

theorem heatPair_stream (h : Speed) (w : Flow) (t : ℝ) (g : Scalar) :
    heatPair h w t (Geometry.streamVelocity g) = heatTest h w t g := by
  funext z
  simp only [heatPair, heatTest, gaussian, curlTerm_eq]

theorem sourcePair_stream (h : Speed) (c : Coefficients) (t : ℝ) (g : Scalar) :
    sourcePair h c t (Geometry.streamVelocity g) = sourceTest h c t g := by
  funext τ z
  simp only [sourcePair, sourceTest, stress, EnergyVector.integrand, sub_sub, curlTerm_eq,
    real_inner_smul_left, integral_const_mul]

theorem Convergence.curl_test (hc : Convergence T h w c t) (hh : Start h)
    (hg : SmoothTest univ g) :
    Integrable (heatTest h w t g) ∧
    Integrable (Function.uncurry (sourceTest h c t g)) (cylinder t) ∧
    (∫ y, curlTerm (rhs T h w c t y) g y) =
      (∫ z, heatTest h w t g z) + ∫ τ in Ioo 0 t, ∫ z, sourceTest h c t g τ z := by
  have hv := Geometry.smoothTest_streamVelocity hg
  simpa only [curlTerm_eq, heatPair_stream, sourcePair_stream] using
    hc.pair_rhs hh (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1)

/-- Test-independent exceptional set for the spatial kernel identities. -/
theorem curl_rhs (hd : WholeEnergy.Data T h w c) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ g : Scalar, SmoothTest univ g →
      (∫ y, curlTerm (rhs T h w c t y) g y) =
        (∫ z, heatTest h w t g z) + ∫ τ in Ioo 0 t, ∫ z, sourceTest h c t g τ z :=
  (convergence hd).mono fun _ hc _ hg => (hc.curl_test hd.start hg).2.2

theorem integrable_heatTest (hd : WholeEnergy.Data T h w c) (ht : t ∈ Ioo 0 T)
    (hg : SmoothTest univ g) : Integrable (heatTest h w t g) := by
  have hv := Geometry.smoothTest_streamVelocity hg
  rw [← heatPair_stream]
  exact ((heat hd ht.1).paired (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1)).right

theorem integrable_sourceTest (hd : WholeEnergy.Data T h w c) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ g : Scalar, SmoothTest univ g →
      Integrable (Function.uncurry (sourceTest h c t g)) (cylinder t) :=
  (convergence hd).mono fun _ hc _ hg => (hc.curl_test hd.start hg).2.1

section Bochner

/-! The same majorant gives a Bochner integral in the Hilbert space
itself. Its value represents the iterated pointwise formula used above. -/

local notation "H" => Lp Vec 2 (volume : Measure Plane)

variable {μ : Measure ℝ} {F : Plane → ℝ → Vec}

/-- A countable family of scalar pairings separates points of the separable
Hilbert space. The inverse on its image is Borel measurable. -/
private theorem measurable_L2 {U : ℝ → H}
    (hU : ∀ v : H, AEMeasurable (fun s => inner ℝ v (U s)) μ) :
    AEStronglyMeasurable U μ := by
  let : MeasurableSpace H := borel _
  let : BorelSpace H := ⟨rfl⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let d := TopologicalSpace.denseSeq H
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let J : H → ℕ → ℝ := fun u n => inner ℝ (d n) u
  have hj : Continuous J := continuous_pi fun n => continuous_const.inner continuous_id
  have hi : Function.Injective J := by
    intro u v he
    have h : (fun x => inner ℝ x u) = fun x => inner ℝ x v :=
      hd.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) he
    exact ext_inner_left ℝ (congrFun h)
  apply AEMeasurable.aestronglyMeasurable
  apply (hj.measurableEmbedding hi).aemeasurable_comp_iff.mp
  exact aemeasurable_pi_iff.mpr fun n => hU (d n)

theorem Absolute.bochner [SFinite μ] (ha : Absolute μ F)
    (hf : (∫⁻ s, two volume (fun y => ‖F y s‖ₑ) ∂μ) < ⊤) :
    ∃ U : ℝ → H, (∀ᵐ s ∂μ, ⇑(U s) =ᵐ[volume] fun y => F y s) ∧ Integrable U μ ∧
      ⇑(∫ s, U s ∂μ) =ᵐ[volume] fun y => ∫ s, F y s ∂μ := by
  classical
  let u : Flow := fun s y => F y s
  let U := fun s => if h : MemLp (u s) 2 volume then h.toLp (u s) else (0 : H)
  have hm : AEMeasurable (fun s => two volume (fun y => ‖F y s‖ₑ)) μ :=
    (ha.joint.prod_swap.eNorm.pow_const (2 : ℕ)).lintegral_prod_right'.pow_const _
  have hu : ∀ᵐ s ∂μ, MemLp (u s) 2 volume := by
    filter_upwards [ae_lt_top' hm hf.ne, ha.joint.prod_swap.prodMk_left] with s hs h
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((two_eq h).symm.trans_lt hs)
  have he : ∀ᵐ s ∂μ, ⇑(U s) =ᵐ[volume] fun y => F y s := by
    filter_upwards [hu] with s hs
    dsimp only [U]
    rw [dite_eq_left hs]
    exact hs.coeFn_toLp
  have hp (v : H) : (fun s => inner ℝ v (U s)) =ᵐ[μ]
      fun s => ∫ y, inner ℝ (F y s) (v y) := by
    filter_upwards [he] with s hs
    rw [real_inner_comm, L2.inner_def]
    exact integral_congr_ae (hs.mono fun y hy => congrArg (inner ℝ · (v y)) hy)
  have hU : Integrable U μ := by
    refine ⟨measurable_L2 (fun v =>
      (ha.paired (Lp.memLp v)).right.aemeasurable.congr (hp v).symm),
      hasFiniteIntegral_iff_eNorm.mpr (lt_of_eq_of_lt (lintegral_congr_ae ?_) hf)⟩
    filter_upwards [hu,he] with s hs h
    rw [Lp.eNorm_def, eLpNorm_congr_ae h]
    exact (two_eq hs.aestronglyMeasurable).symm
  have hval : (∫ s, U s ∂μ) = ha.memLp.toLp _ := by
    apply ext_inner_left ℝ
    intro v
    rw [← integral_inner hU, integral_congr_ae (hp v), ← (ha.paired (Lp.memLp v)).eq,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.memLp.coeFn_toLp] with y hy
    rw [hy, real_inner_comm]
  refine ⟨U, he, hU, ?_⟩
  rw [hval]
  exact ha.memLp.coeFn_toLp

variable {I : Set ℝ} {G : Plane → ℝ → Field}

theorem Duhamel.outer_finite (hd : Duhamel I G) :
    (∫⁻ s in I, two volume (fun y => ‖∫ z, G y s z‖ₑ)) < ⊤ := by
  exact (lintegral_mono fun _ => two_mono (ae_of_all _ fun _ =>
    eNorm_integral_le_lintegral_eNorm _)).trans_lt hd.finite

theorem Duhamel.outer (hd : Duhamel I G) :
    Absolute (volume.restrict I) (fun y s => ∫ z, G y s z) := by
  have hp := measurePreserving_prodAssoc (volume : Measure Plane) (volume.restrict I)
    (volume : Measure Plane)
  have hm : AEStronglyMeasurable (fun q : Plane × ℝ => ∫ z, G q.1 q.2 z)
      (volume.prod (volume.restrict I)) :=
    (hd.joint.comp_quasiMeasurePreserving hp.quasiMeasurePreserving).integral_prod_right'
  exact ⟨hm, (minkowski (fun s y => ‖∫ z, G y s z‖ₑ) hm.prod_swap.eNorm).trans_lt
    hd.outer_finite⟩

/-- Absolute convergence in L², including agreement of the Bochner
integral with the stated pointwise velocity up to null sets. -/
theorem Duhamel.bochner (hd : Duhamel I G) :
    ∃ U : ℝ → H, (∀ᵐ s ∂volume.restrict I, ⇑(U s) =ᵐ[volume] fun y => ∫ z, G y s z) ∧
      IntegrableOn U I ∧ ⇑(∫ s in I, U s) =ᵐ[volume] fun y => ∫ s in I, ∫ z, G y s z :=
  hd.outer.bochner hd.outer_finite

/-- The seven spatial convolutions at lag τ. -/
def sourceSlice (h : Speed) (c : Coefficients) (t : ℝ) : Flow := fun τ y =>
  (∫ z, stress h c t y τ z) +
  ((∑ i, ∫ z, EnergyVector.integrand h (c.first i) (Oseen.first i) t y τ z) +
   (∑ i, ∑ j, ∫ z, EnergyVector.integrand h (c.second i j) (Oseen.second i j) t y τ z))

private def Represents (I : Set ℝ) (u : Flow) (a : Field) : Prop :=
  ∃ U : ℝ → H, (∀ᵐ s ∂volume.restrict I, ⇑(U s) =ᵐ[volume] u s) ∧
    IntegrableOn U I ∧ ⇑(∫ s in I, U s) =ᵐ[volume] a

private theorem Represents.add {u v : Flow} {a b : Field}
    (hu : Represents I u a) (hv : Represents I v b) :
    Represents I (fun s y => u s y + v s y) (fun y => a y + b y) := by
  obtain ⟨U, hU, hi, he⟩ := hu
  obtain ⟨V, hV, hj, hf⟩ := hv
  refine ⟨fun s => U s + V s, ?_, hi.add hj, ?_⟩
  · filter_upwards [hU,hV] with s hs ht
    exact (Lp.coeFn_add (U s) (V s)).trans (hs.add ht)
  rw [integral_add hi hj]
  exact (Lp.coeFn_add _ _).trans (he.add hf)

private theorem Represents.sum {u : Fin 2 → Flow} {a : Fin 2 → Field}
    (hu : ∀ i, Represents I (u i) (a i)) :
    Represents I (fun s y => ∑ i, u i s y) (fun y => ∑ i, a i y) := by
  simp only [Fin.sum_univ_two]
  exact (hu 0).add (hu 1)

private theorem Duhamel.represents (hd : Duhamel I G) :
    Represents I (fun s y => ∫ z, G y s z) (fun y => ∫ s in I, ∫ z, G y s z) :=
  hd.bochner

/-- The entire lag integral converges in the plane L² space. Its Bochner
value plus the propagated initial field represents the prescribed rhs. -/
theorem Convergence.bochner_rhs (hc : Convergence T h w c t) (hh : Start h) :
    ∃ U : ℝ → H, (∀ᵐ τ ∂volume.restrict (Ioo 0 t), ⇑(U τ) =ᵐ[volume] sourceSlice h c t τ) ∧
      IntegrableOn U (Ioo 0 t) ∧
      rhs T h w c t =ᵐ[volume] fun y =>
        Extension.propagated h (w 0) t y + (∫ τ in Ioo 0 t, U τ) y := by
  have h₁ := Represents.sum fun i => (hc.first i).represents
  have h₂ := Represents.sum fun i => Represents.sum fun j => (hc.second i j).represents
  have hr : Represents (Ioo 0 t) (sourceSlice h c t) (fun y =>
      KernelSpace.potential h Oseen.divergence (WholeEnergy.clipped T c.force) t y +
        EnergyVector.annularFlow h c Oseen.J t y) := by
    simp only [potential_eq hh hc.time.2.le]
    exact hc.force.represents.add (h₁.add h₂)
  obtain ⟨U, hu, hi, he⟩ := hr
  refine ⟨U, hu, hi, ?_⟩
  filter_upwards [he] with y hy
  rw [hy, rhs, add_comm, add_assoc]

theorem bochner_rhs (hd : WholeEnergy.Data T h w c) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ U : ℝ → H,
      (∀ᵐ τ ∂volume.restrict (Ioo 0 t), ⇑(U τ) =ᵐ[volume] sourceSlice h c t τ) ∧
      IntegrableOn U (Ioo 0 t) ∧
      rhs T h w c t =ᵐ[volume] fun y =>
        Extension.propagated h (w 0) t y + (∫ τ in Ioo 0 t, U τ) y :=
  (convergence hd).mono fun _ hc => hc.bochner_rhs hd.start

end Bochner

end Finn.PlaneEnergy
