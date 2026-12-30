-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.MildWeakVariation
public import Finn.MildWeakLag
public import Finn.MildWeakData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.MildWeak

/-! From fixed spatial tests to the integrated single-datum identity.
There is no derivative or continuity input on the flow in a strong norm. -/

def Equation (Ω : Set Plane) (h : Speed) (s : ℝ) (U : Flow) : Prop :=
  ∀ t > s, ∀ f : Field, SmoothTest Ω f → (∀ y, divV f y = 0) →
    HasDerivAt (fun u => pairing Ω (U u) f)
      (pairing Ω (U t) (lap f) + h t * pairing Ω (U t) (Dx 0 f)) t

def Trace (Ω : Set Plane) (s : ℝ) (U : Flow) (L : Field → ℝ) : Prop :=
  ∀ f : Field, SmoothTest Ω f → (∀ y, divV f y = 0) →
    Tendsto (fun t => pairing Ω (U t) f) (𝓝[>] s) (𝓝 (L f))

variable {Ω : Set Plane} {I : Set ℝ} {s b t : ℝ} {φ U : Flow} {h : Speed}
  {L : Field → ℝ} {u f g : Field}

private theorem add_right (hu : MemLp u 4 (dx Ω))
    (hf : MemLp f (4/3) (dx Ω)) (hg : MemLp g (4/3) (dx Ω)) :
    pairing Ω u (f+g) = pairing Ω u f + pairing Ω u g := by
  have := Tested.conjugate
  simp only [pairing, Pi.add_apply, inner_add_right]
  exact integral_add (Tested.integrable_inner hu hf) (Tested.integrable_inner hu hg)

private theorem sub_right (hu : MemLp u 4 (dx Ω))
    (hf : MemLp f (4/3) (dx Ω)) (hg : MemLp g (4/3) (dx Ω)) :
    pairing Ω u (f-g) = pairing Ω u f - pairing Ω u g := by
  have := Tested.conjugate
  simp only [pairing, Pi.sub_apply, inner_sub_right]
  exact integral_sub (Tested.integrable_inner hu hf) (Tested.integrable_inner hu hg)

private theorem smul_right (Ω : Set Plane) (u f : Field) (c : ℝ) :
    pairing Ω u (c • f) = c * pairing Ω u f := by
  simp only [pairing, Pi.smul_apply, real_inner_smul_right, integral_const_mul]

private theorem expand (hφ : Smooth Ω I φ) (hu : MemLp u 4 (dx Ω)) (h : Speed) (t : ℝ) :
    pairing Ω u (adj h φ t) =
      pairing Ω u (lap (φ t)) + h t * pairing Ω u (Dx 0 (φ t)) + pairing Ω u (time φ t) := by
  have hl : MemLp (lap (φ t)) (4/3) (dx Ω) := by
    rw [lap_sum]
    exact (((hφ.space 0).space 0).probe.mem _ t).add (((hφ.space 1).space 1).probe.mem _ t)
  have hx : MemLp (h t • Dx 0 (φ t)) (4/3) (dx Ω) := ((hφ.space 0).probe.mem _ t).const_smul _
  have ht := hφ.time.probe.mem (4/3) t
  change pairing Ω u (time φ t + h t • Dx 0 (φ t) + lap (φ t)) = _
  rw [add_right hu (ht.add hx) hl, add_right hu ht hx, smul_right]
  ring

private theorem pair_slope (hφ : Smooth Ω I φ) {r : ℝ} (hr : MemLp (U r) 4 (dx Ω)) :
    slope (fun u => pairing Ω (U u) (φ u)) t r =
      slope (fun u => pairing Ω (U u) (φ t)) t r +
      pairing Ω (U r) (time φ t) + pairing Ω (U r) (remainder φ t r) := by
  have hm := hφ.probe.mem (4/3)
  rw [remainder, sub_right hr (((hm r).sub (hm t)).const_smul _) (hφ.time.probe.mem _ _),
    smul_right, sub_right hr (hm r) (hm t), slope_def_module, slope_def_module,
    smul_eq_mul, smul_eq_mul]
  ring

theorem moving_deriv (w : Lag Ω s b U) (hu : Equation Ω h s U) (ht : t ∈ Ioo s b)
    (hφ : Test Ω I φ) :
    HasDerivAt (fun u => pairing Ω (U u) (φ u)) (pairing Ω (U t) (adj h φ t)) t := by
  have hg := smooth_of_test hφ
  have h₁ := hu t ht.1 (φ t) (hg.probe.slice t) (hφ.2.2.2 t)
  have h₂ := (hu t ht.1 (time φ t) (hg.time.probe.slice t) ((time_test hφ).2.2.2 t)).continuousAt
  have hi : ∀ᶠ r in 𝓝[≠] t, r ∈ Ioo s b := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  have h₃ := w.vanishing (g := remainder φ t) nhdsWithin_le_nhds hi self_mem_nhdsWithin
    (fun r => (((hg.probe.mem _ r).sub (hg.probe.mem _ t)).const_smul _).sub
      (hg.time.probe.mem _ t)) (first_order hg t)
  have hl := (h₁.tendsto_slope.add (h₂.tendsto.mono_left nhdsWithin_le_nhds)).add h₃
  rw [add_zero, ← expand hg (w.mem ht)] at hl
  refine hasDerivAt_iff_tendsto_slope.mpr (hl.congr' ?_)
  filter_upwards [hi] with r hr
  exact (pair_slope hg (w.mem hr)).symm

private theorem moving_cont (w : Lag Ω s b U) (hu : Equation Ω h s U)
    (hφ : Test Ω I φ) : ContinuousOn (fun u => pairing Ω (U u) (φ u)) (Ioo s b) :=
  fun _ ht => (moving_deriv w hu ht hφ).continuousAt.continuousWithinAt

theorem adj_cont (w : Lag Ω s b U) (hh : Continuous h) (hu : Equation Ω h s U)
    (hφ : Test Ω I φ) : ContinuousOn (fun u => pairing Ω (U u) (adj h φ u)) (Ioo s b) := by
  have hd (i : Fin 2) := moving_cont w hu (space_test (space_test hφ i) i)
  have hx := hh.continuousOn.mul (moving_cont w hu (space_test hφ 0))
  refine (((hd 0).add (hd 1) |>.add hx).add (moving_cont w hu (time_test hφ))).congr ?_
  intro r hr
  have hg := smooth_of_test hφ
  dsimp only
  rw [expand hg (w.mem hr), lap_sum]
  erw [add_right (w.mem hr) (((hg.space 0).space 0).probe.mem _ r)
    (((hg.space 1).space 1).probe.mem _ r)]
  rfl

theorem moving_trace (w : Lag Ω s b U) (hsb : s < b) (hL : Trace Ω s U L)
    (hφ : Test Ω I φ) :
    Tendsto (fun u => pairing Ω (U u) (φ u)) (𝓝[>] s) (𝓝 (L (φ s))) := by
  have hg := smooth_of_test hφ
  have hi : ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s b := Ioo_mem_nhdsGT hsb
  have he := w.vanishing (g := fun r => φ r - φ s) nhdsWithin_le_nhds hi
    (hi.mono fun _ hr => hr.1.ne') (fun r => (hg.probe.mem _ r).sub (hg.probe.mem _ s))
    (increment hg s)
  have hlim := (hL (φ s) (hg.probe.slice s) (hφ.2.2.2 s)).add he
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hi] with r hr
  rw [sub_right (w.mem hr) (hg.probe.mem _ r) (hg.probe.mem _ s), add_sub_cancel]

theorem response (w : Lag Ω s b U) (hsb : s < b) (hh : Continuous h) (hu : Equation Ω h s U)
    (hL : Trace Ω s U L) (hφ : Test Ω (Iio b) φ) :
    Response s b (fun t => pairing Ω (U t) (adj h φ t)) (-L (φ s)) := by
  have hg := smooth_of_test hφ
  have hc := adj_cont w hh hu hφ
  have hi := w.integrable hsb (hg.adj hh) hc
  refine ⟨hc,hi,?_⟩
  have hz : Tendsto (fun t => pairing Ω (U t) (φ t)) (𝓝[<] b) (𝓝 0) := by
    have hb : (fun t => pairing Ω (U t) (φ t)) =ᶠ[𝓝 b] (fun _ => 0) := by
      have hk := hg.compact.image continuous_fst
      have hn : b ∉ Prod.fst '' tsupport (Function.uncurry φ) := by
        rintro ⟨p,hp,he⟩
        exact (show p.1 < b from (hg.supp hp).1).ne he
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hn] with t ht
      have he : φ t = 0 := funext fun y => image_eq_zero_of_notMem_tsupport
        (f := Function.uncurry φ) (x := (t,y)) (fun hm => ht ⟨(t,y),hm,rfl⟩)
      simp [pairing,he]
    exact tendsto_const_nhds.congr' (hb.symm.filter_mono nhdsWithin_le_nhds)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hsb
    (fun _ ht => moving_deriv w hu ht hφ)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsb.le).mpr hi) (moving_trace w hsb hL hφ) hz
  rwa [intervalIntegral.integral_of_le hsb.le, integral_Ioc_eq_integral_Ioo, zero_sub] at he

end Finn.MildWeak
