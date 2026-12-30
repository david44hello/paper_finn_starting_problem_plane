-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakTest
public import Finn.DirichletParts
public import Finn.FreeLiftStieltjes
public import Finn.FreeLiftContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

open Weak

/-! The lift is paired on the plane since the test is supported in
the exterior. This leaves no boundary term in either spatial transfer.
The time calculation takes place at each spatial point before Fubini. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Trajectory} {E g : Field}
  {φ : Flow} {I : Set ℝ} {s b : ℝ}

def liftRate (P : Trajectory) (E : Field) (φ : Flow) (t : ℝ) :=
  P.h t * dot (P.lam • E) (time φ t)

private theorem dot_add {f u v : Field} (hf : Continuous f)
    (hu : SmoothTest univ u) (hv : SmoothTest univ v) :
    dot f (u + v) = dot f u + dot f v := by
  simp only [dot, Pi.add_apply, inner_add_right]
  exact integral_add (Dirichlet.int_dot hf hu) (Dirichlet.int_dot hf hv)

private theorem dot_scale (f u : Field) (c : ℝ) :
    dot f (c • u) = c * dot f u := by
  simp only [dot, Pi.smul_apply, real_inner_smul_right, integral_const_mul]

private theorem lap_transfer (hE : Lift E) (hg : SmoothTest univ g) :
    dot E (lap g) = dot (lap E) g := by
  have hd (i : Fin 2) := Vorticity.smooth_Dx hE.1 i
  have he (i : Fin 2) : dot E (Dx i (Dx i g)) = dot (Dx i (Dx i E)) g := by
    unfold dot
    rw [Dirichlet.parts_dot (hd i) hg i, Dirichlet.parts_dot hE.1 (Tested.smooth_Dx hg i) i,
      neg_neg]
  rw [lap_sum, lap_sum, dot_add hE.1.continuous
    (Tested.smooth_Dx (Tested.smooth_Dx hg _) _) (Tested.smooth_Dx (Tested.smooth_Dx hg _) _),
    he, he]
  simp only [dot, Pi.add_apply, inner_add_left]
  exact (integral_add (Dirichlet.int_dot (Vorticity.smooth_Dx (hd 0) 0).continuous hg)
    (Dirichlet.int_dot (Vorticity.smooth_Dx (hd 1) 1).continuous hg)).symm

private theorem whole {v : Field} (hv : SmoothTest Ω v) : SmoothTest univ v :=
  ⟨hv.1, hv.2.1, subset_univ _⟩

private theorem transfer (hE : Lift E) (hφ : Smooth Ω I φ) (P : Trajectory) (t : ℝ) :
    dot ((P.lam * P.h t) • E) (adj P.h φ t) =
      liftRate P E φ t - dot (source P E t) (φ t) := by
  have hg := whole (hφ.probe.slice t)
  have ht := whole (hφ.time.probe.slice t)
  have hd := Tested.smooth_Dx hg 0
  have hx : SmoothTest univ (P.h t • Dx 0 (φ t)) := whole (((hφ.space 0).probe.smul
    (h := fun _ => P.h t) continuous_const).slice t)
  have hu : SmoothTest univ (time φ t + P.h t • Dx 0 (φ t)) :=
    ⟨ht.1.add hx.1, ht.2.1.add hx.2.1, subset_univ _⟩
  have hl : SmoothTest univ (lap (φ t)) := by
    rw [lap_sum]
    have h0 := Tested.smooth_Dx hd 0
    have h1 := Tested.smooth_Dx (Tested.smooth_Dx hg 1) 1
    exact ⟨h0.1.add h1.1, h0.2.1.add h1.2.1, subset_univ _⟩
  have he : dot E (Dx 0 (φ t)) = -dot (Dx 0 E) (φ t) := by
    unfold dot
    rw [Dirichlet.parts_dot hE.1 hg 0, neg_neg]
  have hdE := (Vorticity.smooth_Dx hE.1 0).continuous
  have hlE := Dirichlet.continuous_lap hE.1
  change dot _ (time φ t + P.h t • Dx 0 (φ t) + lap (φ t)) = _
  rw [Tested.dot_smul_left, dot_add hE.1.continuous hu hl, dot_add hE.1.continuous ht hx,
    dot_scale, he, lap_transfer hE hg, liftRate, source,
    Tested.dot_sub_left (u := (P.lam * P.h t ^ 2) • Dx 0 E) (v := (P.lam * P.h t) • lap E)
      (Dirichlet.int_dot (continuous_const.smul hdE) hg)
      (Dirichlet.int_dot (continuous_const.smul hlE) hg),
    Tested.dot_smul_left, Tested.dot_smul_left, Tested.dot_smul_left]
  ring

theorem split_lift (hK : Body K) (hE : Lift E) (hp : P.Solution K T E)
    (hφ : Smooth (exterior K P.a) I φ) {t : ℝ} (ht : t ∈ P.I) :
    let Ω := exterior K P.a
    pairing Ω (P.z E t) (adj P.h φ t) =
      pairing Ω (P.v t) (adj P.h φ t) +
      (liftRate P E φ t - pairing Ω (source P E t) (φ t)) := by
  have hm := Tested.measurable_exterior hK P.a
  have hg := (hφ.adj (FreeLift.continuous_speed hp.2.2.1)).slice t
  dsimp only
  rw [Tested.final_pairing hK hE hp ht hg, Tested.dot_indicator_left hm, transfer hE hφ,
    Tested.pairing_eq_dot hm (hφ.probe.slice t).2.2]

private theorem paired {u : ℝ × Plane → Vec} (hu : Continuous u) (hg : Probe Ω I φ)
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    Integrable (fun p : ℝ × Plane => inner ℝ (u p) (φ p.1 p.2)) (μ.prod volume) := by
  refine (hu.inner hg.cont).integrable_of_hasCompactSupport ?_
  refine hg.compact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
  intro p hp
  exact subset_tsupport (Function.uncurry φ)
    (show φ p.1 p.2 ≠ 0 from fun h => hp (by simp [h]))

theorem source_integrable (hK : Body K) (hE : Lift E) (hp : P.Admissible)
    (hφ : Smooth (exterior K P.a) (Ioo s b) φ) :
    IntegrableOn (fun t => pairing (exterior K P.a) (source P E t) (φ t)) (Ioo s b) := by
  have hh := (FreeLift.continuous_speed hp).comp (continuous_fst (Y := Plane))
  have hc : Continuous (fun p : ℝ × Plane => source P E p.1 p.2) :=
    (continuous_const.mul (hh.pow 2) |>.smul
      ((Vorticity.smooth_Dx hE.1 0).continuous.comp continuous_snd)).sub
    ((continuous_const.mul hh).smul ((Dirichlet.continuous_lap hE.1).comp continuous_snd))
  have he (t : ℝ) := Tested.pairing_eq_dot (Tested.measurable_exterior hK P.a)
    (hφ.probe.slice t).2.2 (source P E t)
  simp_rw [he]
  exact (paired hc hφ.probe (volume.restrict (Ioo s b))).integral_prod_left

/-- Stieltjes cancellation, including a possible singular continuous
part. The time derivative falls only on the test. -/
theorem lift_cancel (hK : Body K) (hE : Lift E) (hp : P.Admissible) (hsb : s < b)
    (hφ : Smooth (exterior K P.a) (Ioo s b) φ) :
    IntegrableOn (liftRate P E φ) (Ioo s b) ∧
    (∫ t in Ioo s b, liftRate P E φ t) =
      -∫ t in Ioo s b, pairing (exterior K P.a) (P.lam • E) (φ t) ∂P.h.measure := by
  have hh := FreeLift.continuous_speed hp
  let e : Field := P.lam • E
  let F := fun (t : ℝ) (y : Plane) => inner ℝ (e y) (φ t y)
  let G := fun (t : ℝ) (y : Plane) => inner ℝ (P.h t • e y) (time φ t y)
  have he : Continuous e := continuous_const.smul hE.1.continuous
  have hF : Integrable (Function.uncurry F) ((P.h.measure.restrict (Ioo s b)).prod volume) :=
    paired (he.comp continuous_snd) hφ.probe _
  have hG : Integrable (Function.uncurry G) ((volume.restrict (Ioo s b)).prod volume) :=
    paired ((hh.comp continuous_fst).smul (he.comp continuous_snd)) hφ.time.probe _
  have h₁ : liftRate P E φ = fun t => ∫ y, G t y := by
    funext t
    simp only [liftRate, dot, G, real_inner_smul_left, integral_const_mul, e]
  have h₂ (t : ℝ) : pairing (exterior K P.a) (P.lam • E) (φ t) = ∫ y, F t y :=
    Tested.pairing_eq_dot (Tested.measurable_exterior hK P.a) (hφ.probe.slice t).2.2 _
  simp_rw [h₁, h₂]
  refine ⟨hG.integral_prod_left, ?_⟩
  rw [integral_integral_swap hG, integral_integral_swap hF, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  have ht : ContDiff ℝ ∞ (fun t => φ t y) := hφ.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hd : Continuous (fun t => time φ t y) :=
    hφ.time.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have H := FreeLift.stieltjes_product (φ := fun t => F t y)
    (ψ := fun t => inner ℝ (e y) (time φ t y)) hh hsb.le
    (continuous_const.inner ht.continuous).continuousOn
    (fun t _ => by
      simpa only [inner_zero_left, add_zero, time, F] using
        (hasDerivAt_const t (e y)).inner ℝ (ht.differentiable (by simp) t).hasDerivAt)
    ((continuous_const.inner hd).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have h0 : F s y = 0 := by simp [F,hφ.probe.zero (left_notMem_Ioo (a := s) (b := b))]
  have h1 : F b y = 0 := by simp [F,hφ.probe.zero (show b ∉ Ioo s b from right_notMem_Ioo)]
  rw [h0, h1, mul_zero, mul_zero, zero_add] at H
  simp only [G,real_inner_smul_left]
  exact eq_neg_of_add_eq_zero_left H.symm

end Finn.MildWeak
