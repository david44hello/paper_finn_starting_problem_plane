-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.Geometry
public import Finn.SpaceTimeWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.EnergyExample

open EnergyTest

/-! A stationary velocity for Lemma 9. The first column of the stress
supplies the transport term and the negative gradient supplies diffusion.
The tests can be nonzero at the initial time. -/

variable {Ω : Set Plane} {T : ℝ} {h : Speed} {f : Field} {φ : Flow}

def stress (h : Speed) (f : Field) : Stress :=
  fun t => h t • tensor f (fun _ => e₁) - grad f

private theorem stress_mem (hh : Start h) (hz : ZeroTrace Ω f (grad f)) :
    MemLp (Function.uncurry (stress h f)) 2 (cylinder Ω T) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have ht : MemLp (tensor f (fun _ => e₁)) 2 (dx Ω) :=
    memLp_pi_iff.mpr fun i => hz.1.const_smul (e₁ i)
  have hd := ht.comp_snd (volume.restrict (Ioo (0 : ℝ) T))
  have hm : MemLp (fun p : ℝ × Plane => h p.1 • tensor f (fun _ => e₁) p.2) 2
      (cylinder Ω T) := by
    refine hd.of_le ((hh.1.comp continuous_fst).aestronglyMeasurable.smul
      hd.aestronglyMeasurable) ?_
    filter_upwards with p
    have hp := ShiftDrift.start_range hh p.1
    rw [norm_smul, Real.norm_of_nonneg hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  exact hm.sub (hz.2.1.comp_snd _)

private theorem test_mem (hφ : MildWeak.Smooth Ω (Iio T) φ) :
    MemLp (Function.uncurry φ) 2 (cylinder Ω T) := by
  unfold EnergyTest.cylinder dx
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact).restrict _

private def temporal (f : Field) (φ : Flow) (p : ℝ × Plane) : ℝ :=
  inner ℝ (f p.2) (MildWeak.time φ p.1 p.2)

private theorem temporal_integral (hT : 0 < T) (hf : MemLp f 2 (dx Ω))
    (hφ : MildWeak.Smooth Ω (Iio T) φ) :
    Integrable (temporal f φ) (cylinder Ω T) ∧
    (∫ p, temporal f φ p ∂cylinder Ω T) = -pairing Ω f (φ 0) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hi : Integrable (temporal f φ) (cylinder Ω T) :=
    inner_integrable (hf.comp_snd _) (test_mem hφ.time)
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi, pairing, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hd : ContDiff ℝ 1 (fun s => φ s y) :=
    (hφ.smooth.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hc : ContDiff ℝ 1 (fun s => inner ℝ (f y) (φ s y)) :=
    (innerSL ℝ (f y)).contDiff.comp hd
  have hac : AbsolutelyContinuousOnInterval (fun s => inner ℝ (f y) (φ s y)) 0 T :=
    hc.contDiffOn.absolutelyContinuousOnInterval
  have he := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    hφ.probe.zero (t := T) (by simp), Pi.zero_apply, inner_zero_right, zero_sub] at he
  refine (integral_congr_ae ?_).trans he
  apply ae_of_all
  intro s
  simpa only [temporal, MildWeak.time, inner_zero_left, add_zero] using
    ((hasDerivAt_const s (f y)).inner ℝ (hd.differentiable one_ne_zero s).hasDerivAt).deriv.symm

private theorem spatial_integral (hz : ZeroTrace Ω f (grad f))
    (hφ : MildWeak.Smooth Ω (Iio T) φ) (i : Fin 2) :
    let A := DualMild.term (fun _ => f) (fun _ => grad f) φ i
    Integrable A (cylinder Ω T) ∧ (∫ p, A p ∂cylinder Ω T) = 0 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  intro A
  have h₁ := hφ.space i
  have h₂ := h₁.space i
  have hi : Integrable A (cylinder Ω T) :=
    (inner_integrable (hz.1.comp_snd _) (test_mem h₂)).add
      (inner_integrable ((hz.2.1.eval i).comp_snd _) (test_mem h₁))
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  refine (integral_add (inner_integrable hz.1 (h₂.probe.mem 2 t))
    (inner_integrable (hz.2.1.eval i) (h₁.probe.mem 2 t))).trans ?_
  exact add_eq_zero_iff_neg_eq.mpr (DualMild.parts hz (h₁.probe.slice t) i).symm

/-- The drift cancels pointwise. Each of the remaining spatial terms
vanishes after integration, leaving the pairing at the lower endpoint. -/
theorem initial (hT : 0 < T) (hz : ZeroTrace Ω f (grad f)) :
    TraceScalar.Initial Ω T h (fun _ => f) (stress h f) f := by
  intro φ hφ
  have hs := MildWeak.smooth_of_test hφ
  obtain ⟨it, et⟩ := temporal_integral hT hz.1 hs
  obtain ⟨i₀, e₀⟩ := spatial_integral hz hs 0
  obtain ⟨i₁, e₁'⟩ := spatial_integral hz hs 1
  have he : density h (fun _ => f) 0 (stress h f) φ =
      temporal f φ + DualMild.term (fun _ => f) (fun _ => grad f) φ 0 +
        DualMild.term (fun _ => f) (fun _ => grad f) φ 1 := by
    funext p
    simp only [density, stress, temporal, DualMild.term, MildWeak.time, MildWeak.space,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, lap, pair, grad, tensor,
      Fin.sum_univ_two, show e₁ 0 = 1 from rfl, show e₁ 1 = 0 from rfl,
      inner_zero_left, inner_add_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [he]
  refine ⟨(it.add i₀).add i₁, ?_⟩
  rw [integral_add' (it.add i₀) i₁, integral_add' it i₀, et, e₀, e₁', add_zero, add_zero]

/-- Every smooth, compactly supported divergence-free field gives a
stationary solution with a square-integrable time-dependent stress. -/
theorem stationary (hh : Start h) (hT : 0 < T) (hf : SmoothTest Ω f)
    (hd : ∀ y, divV f y = 0) :
    TraceEnergy.WeakData Ω T h f (stress h f) (fun _ => f) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hf₀ := Geometry.datum_of_smoothTest hf hd
  have hg : MemLp (grad f) 2 (dx Ω) :=
    memLp_pi_iff.mpr fun i => DualMild.smooth_mem (Tested.smooth_Dx hf i)
  have hz := smooth_zeroTrace hf.1 hf.2.2 hf₀.1 hg
  exact ⟨hf₀, stress_mem hh hz, hf₀.1.comp_snd _,
    ⟨_, hf₀.1.eLpNorm_lt_top, ae_of_all _ fun _ => le_rfl⟩,
    ⟨fun _ => grad f, hg.comp_snd _, ae_of_all _ fun _ => ⟨hz, ae_of_all _ hd⟩⟩,
    initial hT hz⟩

/-- For each obstacle scale one smooth nonzero datum works for every
start and time horizon. Lemma 9 gives a uniform bound with finite cost. -/
theorem nonzero_estimate {K : Set Plane} (hK : Body K) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4),
    let Ω := exterior K a
    ∃ f : Field, SmoothTest Ω f ∧ 0 < eLpNorm f 2 (dx Ω) ∧
      ∀ h, Start h → ∀ T > 0,
      TraceEnergy.WeakData Ω T h f (stress h f) (fun _ => f) ∧
      localMass Ω (fun _ => f) T + wakeMass (fun _ => f) T ≤
        ENNReal.ofReal C * inputMass Ω f (stress h f) T ∧
      ENNReal.ofReal C * inputMass Ω f (stress h f) T < ⊤ := by
  obtain ⟨C, hC, bound⟩ := lemma9_weak hK
  refine ⟨C, hC, ?_⟩
  intro a ha Ω
  obtain ⟨f, hf, hd, _, hp, _⟩ := Geometry.exists_nonzero_exterior_datum hK a
  refine ⟨f, hf, hp, ?_⟩
  intro h hh T hT
  have hw := stationary hh hT hf hd
  exact ⟨hw, bound a ha h hh T hT _ _ _ hw,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Disc.inputMass_lt_top hw.1.1 hw.2.1)⟩

theorem nonzero {K : Set Plane} (hK : Body K) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1/4))
    {h : Speed} (hh : Start h) {T : ℝ} (hT : 0 < T) :
    ∃ f F, TraceEnergy.WeakData (exterior K a) T h f F (fun _ => f) ∧
      0 < eLpNorm f 2 (dx (exterior K a)) := by
  obtain ⟨_, _, examples⟩ := nonzero_estimate hK
  obtain ⟨f, _, hp, hw⟩ := examples a ha
  exact ⟨f, stress h f, (hw h hh T hT).1, hp⟩

end Finn.EnergyExample
