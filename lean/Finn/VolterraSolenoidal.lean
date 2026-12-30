-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraSpace
public import Finn.TestedSpace
public import Finn.VolterraTopOperator

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraSolenoidal

open Window VolterraSpace

/-! Solenoidality and weak differentiation of the low-exponent
reconstruction. The tests are compactly supported on the whole plane
and may meet the boundary. The integral terms use only the stated
Bochner integrability, so the same results apply to individual iterates. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q t : ℝ} {f g : Field} {d : Speed}

/-- The zero-speed velocity constraint for the fixed scale and exponent. -/
def StokesSolenoidal (K : Set Plane) (T : Evolution) (a q : ℝ) : Prop :=
  ∀ s > 0, ∀ w, Good (exterior K a) q w →
    Solenoidal (exterior K a) (T.forward a 0 s 0 w)

/-- Integration by parts for the zero extension of the fixed Stokes
output in a single direction. The test need not vanish on the body. -/
def StokesParts (K : Set Plane) (T : Evolution) (a q : ℝ) (i : Fin 2) : Prop :=
  ∀ s > 0, ∀ w, Good (exterior K a) q w → ∀ g : Field, SmoothTest univ g →
    pairing (exterior K a) (Dx i (T.forward a 0 s 0 w)) g =
      -pairing (exterior K a) (T.forward a 0 s 0 w) (Dx i g)

private def gradient (φ : Plane → ℝ) : Field := fun y => WithLp.toLp 2 fun i => Dx i φ y

private theorem gradient_mem {φ : Plane → ℝ} (hφ : SmoothTest univ φ) (p : ℝ≥0∞) :
    MemLp (gradient φ) p (dx Ω) := by
  apply memLp_piLp_iff.mpr
  intro i
  have hc : Continuous (Dx i φ) := (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hc.memLp_of_hasCompactSupport (μ := volume) (hφ.2.1.fderiv_apply ℝ (axis i))).restrict Ω

private theorem pair_gradient (Ω : Set Plane) (w : Field) (φ : Plane → ℝ) :
    pairing Ω w (gradient φ) = ∫ y, ∑ i, w y i * Dx i φ y ∂dx Ω := by
  simp [pairing, gradient, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem test_mem (hg : SmoothTest univ g) (p : ℝ≥0∞) : MemLp g p (dx Ω) :=
  (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict Ω

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)
  {Y : ℝ → X (exterior K a) q}

/-- Move a dual observation through the time integral before choosing
spatial representatives. Both integrals are justified explicitly. -/
theorem pairing_integral (j : Bool) (i : Fin 2)
    (hi : IntegrableOn (fun r => D.kernel d j i t r (Y r)) (Ioo 0 t))
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    let Ω := exterior K a
    let B := fun r => d r * pairing Ω (component j i (T.forward a 0 (t-r) 0 (P a (Y r)))) g
    IntegrableOn B (Ioo 0 t) ∧
      pairing Ω (∫ r in Ioo 0 t, D.kernel d j i t r (Y r) : X Ω q) g = ∫ r in Ioo 0 t, B r := by
  let L := VolterraTop.observe D.lower hg
  have he : (fun r => L (D.kernel d j i t r (Y r))) =ᵐ[volume.restrict (Ioo 0 t)]
      fun r => d r * pairing (exterior K a)
        (component j i (T.forward a 0 (t-r) 0 (P a (Y r)))) g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    change L (d r • D.op j i (t-r) (Y r)) = _
    rw [map_smul, smul_eq_mul]
    exact congrArg (d r * ·) (VolterraTop.observe_ae D.lower hg
      (D.op_ae (sub_pos.mpr hr.2) j i (Y r)))
  refine ⟨(L.integrable_comp hi).congr he, ?_⟩
  exact (VolterraTop.observe_ae D.lower hg (x := ∫ r in Ioo 0 t, D.kernel d j i t r (Y r))
    EventuallyEq.rfl).symm.trans ((L.integral_comp_comm hi).symm.trans (integral_congr_ae he))

private theorem split (hf : Good (exterior K a) q f) (ht : 0 < t) (j : Bool) (i : Fin 2)
    (hg : MemLp g (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a))) :
    pairing (exterior K a) (D.reconstruct d f Y j i t) g =
      pairing (exterior K a) (component j i (T.forward a 0 t 0 f)) g +
      pairing (exterior K a) (∫ r in Ioo 0 t, D.kernel d j i t r (Y r) : X (exterior K a) q) g := by
  let I := ∫ r in Ioo 0 t, D.kernel d j i t r (Y r)
  rw [← VolterraTop.observe_ae D.lower hg (x := D.reconstruct d f Y j i t) EventuallyEq.rfl,
    Inputs.reconstruct, map_add,
    VolterraTop.observe_ae D.lower hg (free_ae D.stokes D.lower D.upper D.scale hf ht j i),
    VolterraTop.observe_ae D.lower hg (x := I) EventuallyEq.rfl]

/-- The velocity contribution alone has divergence-free zero extension.
No equation, time regularity or bound on the input Y is needed. -/
theorem integral_solenoidal (hs : StokesSolenoidal K T a q)
    (hi : IntegrableOn (fun r => D.kernel d false 0 t r (Y r)) (Ioo 0 t)) :
    Solenoidal (exterior K a)
      (∫ r in Ioo 0 t, D.kernel d false 0 t r (Y r) : X (exterior K a) q) := by
  intro φ hφ
  rw [← pair_gradient, (pairing_integral D false 0 hi (gradient_mem hφ _)).2]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hp := projection_good D.helmholtz D.lower D.scale (Y r)
  simp only [component, Bool.false_eq_true, ↓reduceIte, pair_gradient,
    hs _ (sub_pos.mpr hr.2) _ hp φ hφ, mul_zero, Pi.zero_apply]

/-- Solenoidality at a positive lag for any integrable reconstruction. -/
theorem solenoidal (hs : StokesSolenoidal K T a q) (hf : Good (exterior K a) q f)
    (ht : 0 < t)
    (hi : IntegrableOn (fun r => D.kernel d false 0 t r (Y r)) (Ioo 0 t)) :
    Solenoidal (exterior K a) (D.reconstruct d f Y false 0 t) := by
  intro φ hφ
  rw [← pair_gradient, split D hf ht false 0 (gradient_mem hφ _)]
  simp only [component, Bool.false_eq_true, ↓reduceIte, pair_gradient,
    hs t ht f hf φ hφ, integral_solenoidal D hs hi φ hφ, add_zero]

theorem reconstruct_good (hs : StokesSolenoidal K T a q) (hf : Good (exterior K a) q f)
    (ht : 0 < t)
    (hi : IntegrableOn (fun r => D.kernel d false 0 t r (Y r)) (Ioo 0 t)) :
    Good (exterior K a) q (D.reconstruct d f Y false 0 t) :=
  ⟨Lp.memLp _, solenoidal D hs hf ht hi⟩

/-- Weak differentiation commutes with the integral term, with arbitrary
compact whole-plane vector tests. -/
theorem integral_derivative (i : Fin 2) (hp : StokesParts K T a q i)
    (hv : IntegrableOn (fun r => D.kernel d false 0 t r (Y r)) (Ioo 0 t))
    (hi : IntegrableOn (fun r => D.kernel d true i t r (Y r)) (Ioo 0 t))
    (hg : SmoothTest univ g) :
    pairing (exterior K a) (∫ r in Ioo 0 t, D.kernel d true i t r (Y r) : X (exterior K a) q) g =
      -pairing (exterior K a) (∫ r in Ioo 0 t, D.kernel d false 0 t r (Y r) :
        X (exterior K a) q) (Dx i g) := by
  rw [(pairing_integral D true i hi (test_mem hg _)).2,
    (pairing_integral D false 0 hv (test_mem (Tested.smooth_Dx hg i) _)).2, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h := hp _ (sub_pos.mpr hr.2) _ (projection_good D.helmholtz D.lower D.scale (Y r)) g hg
  simp only [component, Bool.false_eq_true, ↓reduceIte, h, mul_neg]

/-- Distributional derivative on the entire plane of the velocity
extended by zero, for the same input Y in the two Bochner integrals. -/
theorem weak_derivative (i : Fin 2) (hp : StokesParts K T a q i)
    (hf : Good (exterior K a) q f) (ht : 0 < t)
    (hv : IntegrableOn (fun r => D.kernel d false 0 t r (Y r)) (Ioo 0 t))
    (hi : IntegrableOn (fun r => D.kernel d true i t r (Y r)) (Ioo 0 t))
    (hg : SmoothTest univ g) :
    pairing (exterior K a) (D.reconstruct d f Y true i t) g =
      -pairing (exterior K a) (D.reconstruct d f Y false 0 t) (Dx i g) := by
  rw [split D hf ht true i (test_mem hg _), split D hf ht false 0 (test_mem (Tested.smooth_Dx hg i) _),
    integral_derivative D i hp hv hi hg, neg_add]
  exact congrArg (· + _) (hp t ht f hf g hg)

/-- Explicit integral over the plane, using the two zero extensions. -/
theorem zero_extension (hΩ : MeasurableSet (exterior K a))
    (i : Fin 2) (hp : StokesParts K T a q i)
    (hf : Good (exterior K a) q f) (ht : 0 < t)
    (hv : IntegrableOn (fun r => D.kernel d false 0 t r (Y r)) (Ioo 0 t))
    (hi : IntegrableOn (fun r => D.kernel d true i t r (Y r)) (Ioo 0 t))
    (hg : SmoothTest univ g) :
    let Ω := exterior K a
    let v := Ω.indicator (⇑(D.reconstruct d f Y false 0 t))
    let w := Ω.indicator (⇑(D.reconstruct d f Y true i t))
    (∫ y, inner ℝ (w y) (g y)) = -(∫ y, inner ℝ (v y) (Dx i g y)) := by
  have H := weak_derivative D i hp hf ht hv hi hg
  rw [← Tested.dot_indicator_left hΩ, ← Tested.dot_indicator_left hΩ] at H
  exact H

theorem solves_solenoidal (hs : StokesSolenoidal K T a q) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hY : D.Solves d f Y) (ht : 0 < t) :
    Solenoidal (exterior K a) (D.reconstruct d f Y false 0 t) :=
  solenoidal D hs hf ht (D.integrable hd hf hY false 0 ht)

theorem solves_derivative (i : Fin 2) (hp : StokesParts K T a q i) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hY : D.Solves d f Y) (ht : 0 < t)
    (hg : SmoothTest univ g) :
    pairing (exterior K a) (D.reconstruct d f Y true i t) g =
      -pairing (exterior K a) (D.reconstruct d f Y false 0 t) (Dx i g) :=
  weak_derivative D i hp hf ht (D.integrable hd hf hY false 0 ht) (D.integrable hd hf hY true i ht) hg

/-- The nth input to the reconstruction in the Neumann expansion. -/
abbrev neumann (d : Speed) (f : Field) (n : ℕ) : ℝ → X (exterior K a) q :=
  VolterraSolve.term (D.kernel d true 0) (free K T a q true 0 f) n

/-- Absolute summability under the time integral also holds when the
last kernel is changed to velocity or the other spatial derivative. -/
theorem neumann_absolute (hd : Drift d) (hf : Good (exterior K a) q f)
    (j : Bool) (i : Fin 2) (ht : 0 < t) :
    (∑' n, ∫⁻ r in Ioo 0 t, ‖D.kernel d j i t r (neumann D d f n r)‖ₑ) < ⊤ := by
  let B := eLpNorm f (ENNReal.ofReal q) (dx (exterior K a))
  have hb : B < ⊤ := hf.1.eLpNorm_lt_top
  obtain ⟨A,hA,hk⟩ := D.kernel_bound hd true
  obtain ⟨F,hF,hg⟩ := stokes_bound D.stokes D.lower D.upper true
  have hK : VolterraSolve.KernelBound (D.kernel d true 0) (A+F) := by
    intro s r hr x
    have := sub_pos.mpr hr.2
    exact (hk 0 s r hr x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hF.le) (by positivity)) (norm_nonneg _))
  have h₀ (s : ℝ) (hs : 0 < s) : ‖free K T a q true 0 f s‖ₑ ≤
      ENNReal.ofReal ((A+F) * s ^ (-(1/2:ℝ))) * B := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (free_ae D.stokes D.lower D.upper D.scale hf hs true 0)]
    exact (hg a D.scale 0 s hs f hf).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hA.le) (by positivity))) _)
  obtain ⟨L,hL,h⟩ := VolterraSolve.absolute_bound (Y := X (exterior K a) q) ht (add_pos hA hF)
  have hX := h _ _ B hb (D.action hd true 0) hK (D.orbit true 0 f hf) h₀
  obtain ⟨C,hC,hj⟩ := D.kernel_bound hd j
  have he : loss j ∈ Ico (0:ℝ) 1 := by cases j <;> norm_num [loss]
  obtain ⟨_,_,hgain⟩ := Window.duhamel_gain ht hC hL he.1 he.2
  have hfin := (hgain B hb _ hX t ⟨ht,le_rfl⟩).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)
  have hm (n : ℕ) := VolterraSolve.term_meas (D.action hd true 0) (D.orbit true 0 f hf) n
  refine lt_of_le_of_lt (le_trans ?_ (le_add_left le_rfl)) hfin
  rw [← lintegral_tsum (f := fun n r => ‖D.kernel d j i t r (neumann D d f n r)‖ₑ)
    (fun n => ((D.action hd j i).slice (hm n) t).eNorm.aemeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have := sub_pos.mpr hr.2
  rw [← ofReal_norm, ← ofReal_norm, ← mul_assoc, ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hj i t r hr _)

theorem neumann_integrable (hd : Drift d) (hf : Good (exterior K a) q f)
    (n : ℕ) (j : Bool) (i : Fin 2) (ht : 0 < t) :
    IntegrableOn (fun r => D.kernel d j i t r (neumann D d f n r)) (Ioo 0 t) := by
  have hm := VolterraSolve.term_meas (D.action hd true 0) (D.orbit true 0 f hf) n
  exact ⟨((D.action hd j i).slice hm t).aestronglyMeasurable,
    lt_of_le_of_lt (le_tsum (fun k => ∫⁻ r in Ioo 0 t, ‖D.kernel d j i t r (neumann D d f k r)‖ₑ) n)
      (neumann_absolute D hd hf j i ht)⟩

end Finn.VolterraSolenoidal
