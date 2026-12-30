-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityMean

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! The cut equation in terms of the actual whole-plane velocity and q.
The iterated statement requires only slice streams. With local integrability
in space-time we also obtain joint integrability of the tested equation. -/

def cutVelocity (ζ : Scalar) (v : Flow) (ψ : ℝ → Scalar) : Flow :=
  fun t => tilde ζ (v t) (ψ t)

def cutError (ζ : Scalar) (v : Flow) (ψ : ℝ → Scalar) : ℝ → Scalar :=
  fun t => q ζ (v t) (ψ t)

/-- The left side is curl of the cut velocity minus q. The forcing is
curl div of ζF, followed by the order zero, one and two annular terms. -/
def streamBalance (ζ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (ψ : ℝ → Scalar)
    (f : Probe) (p : ST) : ℝ :=
  (curlTerm (cutVelocity ζ v ψ p.1 p.2) (adj h f p.1) p.2 -
      cutError ζ v ψ p.1 p.2 * adj h f p.1 p.2) +
    forceTerm (cutForce ζ F p.1 p.2) (slice f p.1) p.2 +
    errors ζ h v F (slice f p.1) p.1 p.2

def IteratedZero (a : Probe) : Prop :=
  (∀ᵐ t : ℝ, Integrable (slice a t)) ∧ Integrable (fun t => ∫ y, a (t,y)) ∧
    (∫ t, ∫ y, a (t,y)) = 0

variable {ζ : Scalar} {h : ℝ → ℝ} {I : Set ℝ} {Ω : Set Plane}
  {v : Flow} {F : Stress} {ψ : ℝ → Scalar} {f : Probe}

theorem ScalarTest.off (hf : ScalarTest I f) {t : ℝ} (ht : t ∉ I) :
    slice f t = 0 ∧ slice (dt f) t = 0 := by
  have he (y : Plane) : (t,y) ∉ tsupport f := fun hy => ht (hf.2.2 hy).1
  exact ⟨funext fun y => image_eq_zero_of_notMem_tsupport (f := f) (he y),
    funext fun y => by simp [slice, dt, fderiv_of_notMem_tsupport ℝ (he y)]⟩

theorem Dx_zero_fn (i : Fin 2) : Dx i (0 : Scalar) = 0 := by
  ext y
  simp [Dx]

theorem ScalarTest.adj_off (hf : ScalarTest I f) {t : ℝ} (ht : t ∉ I) : adj h f t = 0 := by
  simp [adj, Δs, (hf.off ht).1, (hf.off ht).2, Dx_zero_fn]

theorem stream_difference (hz : Mask ζ) (hs : Streams I v ψ) (hf : ScalarTest I f) :
    ∀ᵐ t : ℝ, ZeroIntegral (fun y => cutBalance ζ h v F f (t,y) -
      streamBalance ζ h v F ψ f (t,y)) := by
  filter_upwards [hs] with t hs
  by_cases he : t ∈ I
  · simpa only [cutBalance, streamBalance, cutVelocity, cutError, add_sub_add_right_eq_sub]
      using (curl_correction hz (hs he) (smooth_adj (h := h) hf.1 t))
  · simp [ZeroIntegral, cutBalance, streamBalance, hf.adj_off he, curlTerm, Dx_zero_fn]

theorem Vanishes.replace {a b : Probe} (ha : Vanishes a)
    (he : ∀ᵐ t : ℝ, ZeroIntegral (fun y => a (t,y) - b (t,y))) : IteratedZero b := by
  have hi : Integrable a (volume.prod volume) := ha.1
  have hb : ∀ᵐ t : ℝ, Integrable (slice b t) := by
    filter_upwards [hi.prod_right_ae, he] with t ht hd
    have hh := ht.sub' hd.1
    simp only [sub_sub_cancel] at hh
    exact hh
  refine ⟨hb, ha.time ?_⟩
  filter_upwards [hb, he] with t ht hd
  intro ha'
  exact sub_eq_zero.mp ((integral_sub ha' ht).symm.trans hd.2)

/-- Tested cut vorticity equation for arbitrary space-time tests, with no
joint regularity assumption on the selected potentials. -/
theorem stream_equation (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω)
    (hz : Mask ζ) (hs : Streams I v ψ) (hf : ScalarTest I f) :
    IteratedZero (streamBalance ζ h v F ψ f) :=
  (cut_equation hm ho hz hf).replace (stream_difference hz hs hf)

/-- Space-time integrability of the first-order stream data only. It is
enough to have this on a neighborhood of the annulus and time support
after extending the data. -/
structure LocalStreamData (v : Flow) (ψ : ℝ → Scalar) : Prop where
  potential : LocallyIntegrable (Function.uncurry ψ) volume
  rotated : ∀ i, LocallyIntegrable (fun p : ST => U (v p.1 p.2) i) volume

def CompactFactor (a : Probe) := Continuous a ∧ HasCompactSupport a

theorem CompactFactor.add {a b : Probe} (ha : CompactFactor a) (hb : CompactFactor b) :
    CompactFactor (a + b) := ⟨ha.1.add hb.1, ha.2.add hb.2⟩

theorem CompactFactor.left {a b : Probe} (ha : Continuous a) (hb : CompactFactor b) :
    CompactFactor (a * b) := ⟨ha.mul hb.1, hb.2.mul_left⟩

theorem CompactFactor.right {a b : Probe} (ha : CompactFactor a) (hb : Continuous b) :
    CompactFactor (a * b) := ⟨ha.1.mul hb, ha.2.mul_right⟩

theorem ScalarTest.d (hf : ScalarTest I f) (i : Fin 2) : ScalarTest I (d i f) :=
  ⟨smooth_d hf.1 i, hf.2.1.fderiv_apply ℝ (0, axis i),
    (tsupport_fderiv_apply_subset ℝ _).trans hf.2.2⟩

theorem ScalarTest.dt (hf : ScalarTest I f) : ScalarTest I (dt f) :=
  ⟨smooth_dt hf.1, hf.2.1.fderiv_apply ℝ (1, 0),
    (tsupport_fderiv_apply_subset ℝ _).trans hf.2.2⟩

theorem ScalarTest.factor (hf : ScalarTest I f) : CompactFactor f := ⟨hf.1.continuous, hf.2.1⟩

theorem adj_factor (hh : Continuous h) (hf : ScalarTest I f) :
    CompactFactor (Function.uncurry (adj h f)) := by
  have he : Function.uncurry (adj h f) = dt f + (h ∘ Prod.fst) * d 0 f +
      (d 0 (d 0 f) + d 1 (d 1 f)) := by
    funext p
    simp only [Function.uncurry, adj, Δs, Dx_slice hf.1, Dx_slice (smooth_d hf.1 _)]
    rfl
  rw [he]
  exact (hf.dt.factor.add (CompactFactor.left (hh.comp continuous_fst) (hf.d 0).factor)).add
    (((hf.d 0).d 0).factor.add ((hf.d 1).d 1).factor)

theorem Dx_adj_factor (hh : Continuous h) (hf : ScalarTest I f) (i : Fin 2) :
    CompactFactor (fun p : ST => Dx i (adj h f p.1) p.2) := by
  have he : (fun p : ST => Dx i (adj h f p.1) p.2) = Function.uncurry (adj h (d i f)) := by
    funext p
    rw [Dx_adj hf.1, Dx_slice hf.1]
    rfl
  rw [he]
  exact adj_factor hh (hf.d i)

theorem LocalStreamData.defect_integrable (hl : LocalStreamData v ψ)
    (hh : Continuous h) (hz : Mask ζ) (hf : ScalarTest I f) (i : Fin 2) :
    Integrable (fun p : ST => defect (v p.1) (ψ p.1) i (Dx i ζ * adj h f p.1) p.2) := by
  have ha := (smooth_Dx hz.smooth i).continuous.comp (continuous_snd (X := ℝ))
  have hb := (smooth_Dx (smooth_Dx hz.smooth i) i).continuous.comp (continuous_snd (X := ℝ))
  have hc := CompactFactor.left ha (adj_factor hh hf)
  have hd := (CompactFactor.left ha (Dx_adj_factor hh hf i)).add ((adj_factor hh hf).right hb)
  have he := hl.potential.integrable_smul_right_of_hasCompactSupport hd.1 hd.2
  have hu := (hl.rotated i).integrable_smul_right_of_hasCompactSupport hc.1 hc.2
  simp only [defect, Dx_mul (smooth_Dx hz.smooth i) (smooth_adj hf.1 _)]
  exact he.sub hu

theorem stream_integrable (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω)
    (hz : Mask ζ) (hl : LocalStreamData v ψ) (hh : Continuous h) (hf : ScalarTest I f) :
    Integrable (streamBalance ζ h v F ψ f) := by
  have hi := (cut_equation hm ho hz hf).1
  have hd := hl.defect_integrable hh hz hf
  convert hi.sub ((hd 0).add (hd 1)) using 1
  funext p
  simp only [streamBalance, cutBalance, cutVelocity, cutError, Pi.sub_apply, Pi.add_apply,
    defect, curlTerm, Dx_mul hz.smooth (smooth_adj hf.1 _),
    Dx_mul (smooth_Dx hz.smooth _) (smooth_adj hf.1 _), q, Δs, Fin.sum_univ_two,
    Pi.mul_apply]
  simp [tilde, U, Geometry.streamVelocity]
  ring

theorem stream_equation_joint (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω)
    (hz : Mask ζ) (hs : Streams I v ψ) (hl : LocalStreamData v ψ) (hh : Continuous h)
    (hf : ScalarTest I f) : Vanishes (streamBalance ζ h v F ψ f) := by
  have hi : Integrable (streamBalance ζ h v F ψ f) (volume.prod volume) :=
    stream_integrable hm ho hz hl hh hf
  exact ⟨hi, (integral_prod _ hi).trans (stream_equation hm ho hz hs hf).2.2⟩

end Finn.Vorticity
